"""Optional offline browser regression with Playwright and Chromium."""

import csv
import os
from pathlib import Path
import random
from playwright.sync_api import sync_playwright
from game import outcomes
from onset import solve

HERE = Path(__file__).resolve().parent


def main():
    errors = []
    with sync_playwright() as pw:
        browser = pw.chromium.launch(headless=True, executable_path=os.getenv("CHROMIUM"))
        page = browser.new_page(viewport={"width": 1280, "height": 925})
        page.on("pageerror", lambda e: errors.append(str(e)))
        page.on("console", lambda c: errors.append(c.text) if c.type == "error" else None)
        page.goto((HERE / "explorer.html").as_uri(), wait_until="networkidle")
        assert page.locator("#onset").inner_text() == "270,129"
        for a in [44, 12, 16, 2, 236, 512, 36, 510]:
            page.select_option("#step", str(a))
            assert page.locator("#onset").inner_text().replace(",", "") == str(solve(a).onset)
            for width in [320, 384, 736, 980, 1240]:
                page.set_viewport_size({"width": width, "height": 900})
                assert page.evaluate("""() => document.documentElement.scrollWidth <= innerWidth &&
                    [...document.querySelectorAll("table")].every(
                    t => t.scrollWidth <= t.parentElement.clientWidth + 1)"""), (a, width)
        page.select_option("#step", "44")
        page.locator('[data-residue="28"]').click()
        idx = page.locator("#block")
        assert idx.input_value() == "511"
        for control, want in [("#minus", 510), ("#jump", 511), ("#plus", 512)]:
            page.locator(control).click()
            assert idx.input_value() == str(want)
        idx.fill("0")
        idx.press("Enter")
        assert idx.input_value() == "0"
        page.select_option("#step", "236")
        page.locator("#back").click()
        page.locator("#more").click()
        page.select_option("#res", "1")
        assert page.locator("#evidence").inner_text().endswith("first row.")
        data = page.evaluate("""() => Array.from({length:256},(_,idx) => {
          const g=compute(2*(idx+1)), m=g.last, r=m<0?0:m%g.a, k=Math.floor(m/g.a);
          return [g.a,m+1,m<0||g.loss(r,k)!==g.loss(r,k+3),
            Array.from({length:g.b},(_,u)=>[g.phase(u*g.d),g.timing[u]?.f??-1,g.timing[u]?.m??-1])];
        })""")
        with (HERE / "periods.csv").open(encoding="utf-8") as src:
            rows = list(csv.DictReader(src))
        for (a, mu, confirmed, values), row in zip(data, rows, strict=True):
            ans = solve(a)
            assert (a, mu, confirmed) == (int(row["a"]), int(row["onset"]), True)
            for u, (phase, f, m) in enumerate(values):
                assert ans.phases[u] == phase
                assert (u in ans.times) == (f >= 0)
                if f >= 0:
                    assert [f, m] == [ans.times[u].first, ans.times[u].start]
        count = 0
        for a in [2, 4, 6, 8, 10, 12, 16, 36, 44, 76, 88, 140, 188, 236, 360, 460, 512]:
            direct = outcomes(a, 5000 * a)
            rng = random.Random(a)
            points = [rng.randrange(len(direct)) for _ in range(5000)]
            got = page.evaluate("""([a,points]) => {const g=compute(a);
                return points.map(n=>g.loss(n%a,Math.floor(n/a)))}""", [a, points])
            assert got == [direct[n] for n in points], a
            count += len(points)
        browser.close()
    assert not errors, errors
    print("All 256 onsets, final mismatches where present, phases and core timings agreed.")
    print(f"{count} deterministic probes agreed with the direct heap recurrence.")
    print("Checked navigation and widths from 320 to 1240 pixels. No browser errors.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This test requires Python assertions.")
    main()
