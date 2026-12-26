# Eventual Periodicity of Misère Integral Subtraction-Division Games

[Manuscript](paper/main.pdf) · [Interactive explorer](checks/explorer.html) · [LaTeX](paper/main.tex) · [Lean entry point](Misere.lean) · [Verification log](logs/verification.txt) · [Prior art](PRIOR_ART.md)

This project answers [Question (7) in §6 of Éric Sopena's paper](https://arxiv.org/pdf/1509.04199v2#page=17) for one heap. A player may subtract $a$ or $2a$ without going below zero, or halve a **positive even** heap. A player with no legal move wins. The Boolean $L_a(n)$ is true for a loss by the next player. In particular $L_a(0)$ is false.

## Results

For even $a\ge4$, write $a=2^s b$ with $b$ odd and put $q=2^{s-1}$. The least preperiod $\mu(a)$ is the earliest heap from which any positive period works. Heap indexing begins at zero.

| Question | Result | Endpoint in the Lean namespace `Misere` |
|---|---|---|
| Eventual periodicity | $L_a(n+3a)=L_a(n)$ for all sufficiently large $n$ | [`eventual_periodicity`](Misere/Period.lean) |
| Least eventual period | Exactly $3a$. Every eventual shift is a multiple of $3a$. | [`least_eventual_period`](Misere/Minimality.lean), [`eventual_period_iff`](Misere.lean) |
| Effective bounds | $a+3\le\mu(a)\le 6ab\,2^{b-1}(2^s+1)$ | [`onset_lower_bound`](Misere/TwiceOddOnset.lean), [`effective_period`](Misere/Period.lean) |
| Exact preperiod | A finite calculation uses $(12q+5)a$ direct outcomes and the first and final times on each active cycle. | [`Params.onset_iff`](Misere/Onset.lean), [time rules](Misere/Times.lean) |
| Independent test | Check shifts from $N$ through $\max(2N,N+2a)+3a-1$ and a failure at $N-1$ for positive $N$. | [`window_iff`, `exact_window_iff`](Misere/Certificate.lean) |
| Sopena's Table 2 | All 14 preperiods and two interpretations of the counts are verified by the kernel. | [`Table.test_sound`](Misere/Finite.lean), [individual rows](Misere/Table2.lean) |

The period characterization also holds at $a=2$, where the preperiod is zero. Every even $a\ge4$ has a nonempty preperiod. No conclusion here concerns disjunctive sums or the normal-play Grundy sequence.

### Closed formulas

* If $a=2^s$ with $s\ge2$, then $\mu(a)=3a(a-3)/2+1$. See [`power_two_onset`](Misere/Powers.lean).
* If $a=2b$ with odd $b\ge3$, put $H=\lfloor\log_2(b-1)\rfloor$. Set $\delta=1$ when $\nu_2(b-1)$ is odd and $\delta=2$ otherwise. With $M=2^{H-1}\delta-1$, we get $\mu(a)=(6M+1)a+2(b-2^H)+1$. See [`twice_odd_onset` and `twice_odd_log`](Misere/TwiceOddOnset.lean), where $h=H-1$.

### Proof at a glance

Write $X_r(k)=L_a(ka+r)$. The subtractions stay in one column. For $0<r<a$ with $\nu_2(r)<s$, induction gives every row, including early changes of phase. Column zero is purely periodic. The other residues are $2^s u$. Their halving dependencies follow the permutation $T$ inverse to doubling modulo $b$.

Let $A_u(i)=X_{2^s u}(6i+4)$, and let $c_u$ indicate a change of parity between $u$ and $T(u)$. For $i\ge q$, the six-row recurrence gives

$$
A_u(2i+2)=A_u(2i+1)
=A_{T(u)}(i)\lor\bigl(c_u\land A_u(2i)\bigr).
$$

At a change of parity a true state persists after time $2q$. Every nonzero cycle contains such an edge. The finite interval $[q,2q]$ determines whether the entire cycle settles to true or false. Every column therefore has exactly one losing phase modulo three in its tail. The odd-heap word and the zero column exclude every shorter period.

## Reproduce the formal verification

The pin is [Lean 4.24.0](lean-toolchain) with [Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). The [manifest](lake-manifest.json) fixes the transitive packages. Run the following commands from the project root with Git, Lean and Lake on your path. An elan installation can select the indicated toolchain.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run scripts/Replay.lean
```

For a clean logged run, use Python 3.10 or later and run `python scripts/verify_lean.py`. This checks Git revisions and tracked dependency files, runs `lake clean Misere`, checks that no project oleans remain, rebuilds the project, audits all public theorems and runs kernel replay. The external dependency cache is retained.

* [Versions](logs/versions.txt), [clean step](logs/clean.log), [build](logs/build.log), [axioms](logs/axioms.log), [replay](logs/replay.log) and [source hashes](logs/sources.sha256) are included.
* [`Audit.lean`](Audit.lean) prints the definitions, principal statements and axiom dependencies. Only subsets of `propext`, `Classical.choice` and `Quot.sound` occur. There are no project axioms or proof placeholders and no reliance on native evaluation as proof.
* [`Replay.lean`](scripts/Replay.lean) starts from external libraries and rechecks the project declarations at trust level zero using Lean's own kernel. Compiler-generated partial evaluators are absent from the logical environment. The logical definitions, termination proofs and all theorems are included. This is a fresh run of the same kernel, with the pinned external libraries as trusted imports.
* The [finite certificates](Misere/Table2.lean) form a separate build target. No general theorem imports them. Their hexadecimal words are proposed values that must pass every game equation, a last-failure test, the full shift window and both count tests. Each certificate uses `decide +kernel`.

## Compute and check examples

[Open the offline explorer](checks/explorer.html) to view any even step through 512. Choose a residue to inspect the first and permanent true states of its cycle and the outcomes in any six-row block up to index one billion. The page runs locally without a server or network connection.

The main Python checks need only the standard library on Python 3.10 or later. The numerical checks are separate from the universal Lean proof.

```sh
python checks/onset.py 4 12 44 236
python checks/onset.py 44 --details
python checks/verify.py --quick
python checks/export_table.py
python checks/verify.py
```

[`game.py`](checks/game.py) computes the recurrence directly and includes a second move-set implementation. [`onset.py`](checks/onset.py) computes only the short prefix before applying the cycle rules. For example, $a=44$ uses 1,276 initial outcomes. The marker in column $u=3$ first appears in the test interval at time 2, but its permanent run begins at 1,023. The last mismatch is at heap 270,128, so the onset is **270,129**.

[`verify.py`](checks/verify.py) recomputes outcomes, checks the valuation and zero formulas, verifies the core halving map, tests all complete six-row blocks in the first 4,096 rows and compares the timing result with the direct finite-window certificate. The quick test covers all even steps from 2 through 80. The full test covers 2 through 512 and separately compares the twice-odd formula with the timing algorithm at 1,000 odd values of $b$. It is intentionally substantial. The $a=236$ window alone contains 371,195,146 heaps. The full test needs about 1 GB of available RAM.

* [Table 2 comparison](checks/table2.csv) lists the printed numbers and the two exact exception counts. The printed values match the count of $n$ where $L_a(n)\ne L_a(n+3a)$. Comparing each $n$ with the eventual pattern extended backwards gives the second count. For $a=8$ these counts are 6 and 9.
* [Full survey](checks/periods.csv) and [summary](checks/summary.txt) report 256 successful cases, including 1,262,583,608 direct heap outcomes in the window and structure runs. The largest least onset was 185,596,865 at $a=236$.
* Use `python checks/verify.py --generate` to regenerate both CSV files and the summary, and `python checks/export_table.py --write` to regenerate the Lean certificate module. The ordinary commands only compare against the supplied data.

The optional interface test `python checks/test_explorer.py` uses Playwright with Chromium. Set the `CHROMIUM` environment variable to a local Chromium-family executable if needed. [Browser checks](logs/explorer.txt) cover the timings, outcomes, controls and layouts.

## Proof files

| Files in [Misere](Misere) | Scope |
|---|---|
| [Game](Misere/Game.lean), [Columns](Misere/Columns.lean) | Well-founded Boolean recursion, move semantics, terminals, subtraction rows, halving, exact lower layers and column zero |
| [Core](Misere/Core.lean), [Transitions](Misere/Transitions.lean) | Valuation decomposition, the permutation on `Fin b`, its halving rule and the six-row table |
| [Orbits](Misere/Orbits.lean), [Dynamics](Misere/Dynamics.lean), [Stability](Misere/Stability.lean) | Finite cycles, paired updates, parity changes and quantitative stabilization |
| [Period](Misere/Period.lean), [Minimality](Misere/Minimality.lean) | Common tail, even and odd period arguments |
| [Certificate](Misere/Certificate.lean), [Times](Misere/Times.lean), [Onset](Misere/Onset.lean) | Finite test, first and final state times, exact onset |
| [Powers](Misere/Powers.lean), [TwiceOdd](Misere/TwiceOdd.lean), [TwiceOddOnset](Misere/TwiceOddOnset.lean) | Last lower-layer mismatch, closed formulas and nonzero lower bound |
| [Finite](Misere/Finite.lean), [Table2](Misere/Table2.lean) | Certificate soundness and 14 numerical proofs |

## Manuscript and provenance

The [English manuscript](paper/main.pdf) is self-contained. It was typeset with Tectonic 0.17.0+20260731 from [`paper/main.tex`](paper/main.tex). Run `tectonic paper/main.tex` from this directory, or use `latexmk -pdf main.tex` inside `paper` with an appropriate TeX distribution. The bibliography is inline. [Compilation output](logs/compile.log), a [proof map](paper/PROOF_SKELETON.md) and [audit notes](paper/PROOF_AUDIT.md) accompany the paper.

The requester supplied the project brief and key proof ideas. OpenAI Codex developed the arguments, derived the quantitative refinements, wrote the formalization, scripts and paper, and performed the checks. The [search report](PRIOR_ART.md) describes what was found and what could not be checked. Neither priority nor independent human peer review is claimed.
