# Prior art and claim boundaries

Search performed on 26 December 2026. The search began before development of the proof. Follow-up queries checked related formalizations and refined preperiod statements.

## Finding

I found no public proof, among the records and proof files examined, that covers **every** even step \(a\ge4\) for the **single-heap misère** game with subtractions \(a,2a\) and exact division by 2. I also found no earlier statement establishing minimality of \(3a\), the finite timing rules or the closed preperiod formulas proved here. This is a scoped negative search result. Publication priority and independent human review remain open.

The problem, proposed lower-layer and zero-column formulas, six-row Boolean transitions, parity-change idea and odd-word minimality argument came from the requester. Their inclusion in this project does not establish who first conceived them. The manuscript develops the proofs and adds a paired time recurrence, a cycle test, effective bounds and exact-onset results. Its claims concern the mathematical results, without an assertion of first discovery.

## Primary record and conventions

* Éric Sopena, [*i-MARK: A New Subtraction Division Game*](https://arxiv.org/abs/1509.04199), first submitted 14 September 2015, revised 9 November 2015. The [17-page v2 PDF](https://arxiv.org/pdf/1509.04199v2) was read in full. The [journal article](https://doi.org/10.1016/j.tcs.2016.03.002) appeared in *Theoretical Computer Science* **627** (2016), 90–101. The question numbers and pages used here refer to the arXiv version.
* Sections 1.1 and 1.3 give the terminology and exact-divisibility restriction. Theorem 1 and Sections 2–4 concern normal play. In particular Theorem 11 treats the odd-heap part of a normal Sprague–Grundy sequence. Its phase convention cannot be carried over to misère play.
* Section 5 opens with the no-move-wins rule. A sentence at the end of p. 12 labels the empty position inconsistently. The proofs of Theorem 16 and Lemma 17, Lemma 18, and the initial entries in Table 1 agree with the winning empty heap. We use that rule for **all** terminals. Division of zero would be a self-loop and is excluded. An odd heap below \(a\) is terminal, whereas a positive even heap below \(a\) can be halved.
* Theorem 19 in [§5.2, p. 14](https://arxiv.org/pdf/1509.04199v2#page=14) covers odd \(a\) and \(a=2\). The general abstract about pure periodicity must be read with the hypotheses of these theorems. [Table 2, p. 16](https://arxiv.org/pdf/1509.04199v2#page=16) reports computations. [Question (7), §6, p. 17](https://arxiv.org/pdf/1509.04199v2#page=17) asks about the remaining even parameters. The definition on p. 3 permits a preperiod.
* [The table comparison](checks/table2.csv) reproduces all 14 lengths and all 14 printed exception counts. The counts coincide with the number of indices where \(L(n)\ne L(n+3a)\). Comparing each heap directly with its eventual phase gives a different count in 12 of the 14 cases. Both counts identify the same final exceptional heap. This observation describes the numbers on the page, without inferring which program produced them.

## Nearby results and quantified scope

I inspected all three texts and matched their normalized titles across arXiv, DataCite and Crossref. [The bibliographic log](logs/references.json) gives the titles, journal metadata and PDF hashes. The optional local bibliography helper was unavailable. Its distinct automated precheck is marked **[UNVERIFIED]** for all three entries.

| Work | Result inspected | Relation to Question (7) |
|---|---|---|
| [Sopena, 2015/2016](https://arxiv.org/pdf/1509.04199v2) | Theorem 19 gives pure \(3a\)-periodicity for \(a=2\) or odd \(a\). | The same moves and convention, with the queried parameters explicitly left open. |
| O. Friman and G. Nivasch, [*Some i-Mark games*](https://arxiv.org/pdf/2007.00721), [TCS **885** (2021), 116–124](https://doi.org/10.1016/j.tcs.2021.06.032) | Theorem 1 treats \(S=[1,t-1]\), \(d\equiv1\pmod t\). Theorems 2–3 treat \(S=\{2\}\) with one odd divisor. Theorems 5–7 study return gaps in the Grundy sequence for \(S=\{1\},D=\{2,3\}\). | These are normal-play Sprague–Grundy results. Their resolution of a Sopena problem concerns a different question. |
| G. Nivasch and O. Rubinstein, [*A convergence technique for the game i-Mark*](https://arxiv.org/pdf/2503.23196), [TCS **1057** (2025), 115557](https://doi.org/10.1016/j.tcs.2025.115557) | Theorem 2 gives a convergence bound depending on \(1<d_1<d_2\) for subtraction 1. The restricted-seed experiment concerns subtractions 1 and 3 with divisors 2 and 3. | Convergence of guesses to true Grundy values differs from periodicity of a misère outcome word. See also the [authors' publication list](https://www.gabrielnivasch.org/academic/publications). |

Related expository sources were also checked. The discussion of Problem A1 in [*Games of No Chance 5*](https://library.slmath.org/books/Book70/files/1005.pdf#page=3) and [*Games of No Chance 6*](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=3) refers to the example with subtraction 1 and divisor 2. Šimon Lomič's 2019 thesis [*Taking and Breaking Games*, §3.3.7](https://www.itspy.cz/wp-content/uploads/2019/10/49_prace.pdf#page=87) distinguishes the variants and summarizes known cases. The introductory reference to Sopena in [Abrams and Cowen-Morton, *A family of Nim-like arrays: stabilization*](https://library.slmath.org/books/Book71/files/GONC6-13.pdf#page=3) is contextual. None of those passages gives the universal even-step theorem.

## Public proofs and commits checked

1. In `keithhb33/math-finds`, [commit a28bf938](https://github.com/keithhb33/math-finds/commit/a28bf9380850c76b3059abadd0c51b94acd8ad1b) is dated 6 December 2026 in its recorded UTC−05:00 time zone. I inspected the [prior-art note](https://github.com/keithhb33/math-finds/blob/a28bf9380850c76b3059abadd0c51b94acd8ad1b/problems/imark-sharp-convergence/prior-art.md), [game definition](https://github.com/keithhb33/math-finds/blob/a28bf9380850c76b3059abadd0c51b94acd8ad1b/problems/imark-sharp-convergence/lean/Game.lean) and [optimality theorem](https://github.com/keithhb33/math-finds/blob/a28bf9380850c76b3059abadd0c51b94acd8ad1b/problems/imark-sharp-convergence/lean/Optimal.lean). The game uses mex, with subtractions 1 and 3 and divisors 2 and 3. For each cutoff \(c\), `IMark.uniformCutoff_iff` characterizes success by \(c\ge23\). Success means agreement with the true Grundy value for all starts \(6k\), \(k\ge1\), all permitted triples \((x,0,y)\) with \(1\le x\le4\), \(1\le y\le3\), and all offsets at least \(c\).
2. In `1337isnot1337/solved-conjectures`, [commit 0f7b8460](https://github.com/1337isnot1337/solved-conjectures/commit/0f7b846075f7f3d9d007560bd03a58a74c71f815), recorded 13 December 2026 at UTC−06:00, concerns NHLOCAL's gap problem. The [Lean file inspected at revision 28d7851d](https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/lean/Conjectures/NHLocalIMark.lean) proves `NHLocal.IMark.sharp_gap`. For a natural \(c\), every interval \((n,n+c]\) with \(n\ge0\) contains a heap of Grundy value 3 if and only if \(c\ge240\). The game has subtraction 1 and divisors 2 and 3. A [later verification commit](https://github.com/1337isnot1337/solved-conjectures/commit/53f6b40ee09b3615b7dd8a1827093d8c5ce6f0a6) registers a checker.

These files were read for scope. No external proof or certificate enters this project's Lean dependencies.

## Search record and limitations

The search combined the following stems with spelling, punctuation and accent variants, exact-title and author queries, date-restricted queries for 2024–2026, and a specific check for work after 25 June 2026.

```text
1509.04199
Sopena Question 7
i-MiMark periodicity
i-MiMark even a
misere subtraction division games
integral subtraction division 3a
i-Mark preperiod
Sopena misere conjecture
```

* The arXiv full-text literature search, arXiv-targeted web searches, journal records and author bibliography were checked against the three primary PDFs. Initial attempts at the public export API timed out or returned HTTP 429. Successful follow-up searches for `all:"i-MiMark"` found zero metadata hits, while `(all:"i-Mark" AND all:"subtraction") OR all:"i-MiMark"` retrieved the 2015 and 2020 preprints. The [broader title query](https://export.arxiv.org/api/query?search_query=ti%3A%22i-Mark%22%20AND%20%28ti%3Agame%20OR%20ti%3Agames%20OR%20abs%3AGrundy%29&max_results=100) retrieved all three papers, with no additional entries. [Semantic Scholar's record of the original paper](https://www.semanticscholar.org/paper/483536e203252c78d5f5d7ebcc9bb536352ea154) returned the Friman–Nivasch and Nivasch–Rubinstein citations. [OpenAlex](https://openalex.org/W2254646137) reported four citations to the journal record, but the filtered citing-work endpoint returned HTTP 429. Direct Google Scholar retrieval also returned HTTP 429. I do not infer that the two-item list is complete.
* Six successful [Zenodo records API](https://zenodo.org/api/records?q=%22i-MiMark%22) queries gave zero records for the exact search strings `"i-MiMark"`, `"1509.04199"`, `"i-Mark" AND "Sopena"`, `"subtraction division" AND "game"`, `"Sopena" AND "misere"` and `"misère" AND "subtraction division"`. A supplementary [DataCite query](https://api.datacite.org/dois?query=%22i-MiMark%22%20OR%20%28%22i-Mark%22%20AND%20%22Sopena%22%29%20OR%20%221509.04199%22) returned the three arXiv works listed above.
* GitHub searches separately covered repository descriptions, default-branch file contents and commit messages. Searches included `"i-MiMark"`, `"1509.04199"`, `"Sopena" "misere"`, `"i-Mark" "preperiod"`, `"subtraction division" "Sopena"` and `"i-Mark" "Grundy"`. Additional commit queries included `"Sopena Question 7"`, `"iMiMark"`, `"MiMark" "Sopena"` and `"i-Mark" "misère"`. I examined the repositories and commits above, and found secondary mentions in bibliographies, indexes and OEIS mirrors. Rate limits affected some API calls. Follow-up searches and direct access to the pinned files were successful. This was not an exhaustive scan of all Git histories.
* Material circulated privately, deposited under unrelated terms, missed by indexes, or published after this search may supersede the assessment. No outside referee or separate model adjudicated the novelty claim.

## Formatting references

The LaTeX sources of [OddBox12](https://github.com/raqeraw1215/odd-box12-lean/blob/main/paper/OddBox12.tex), [SymmetricFour](https://github.com/raqeraw1215/symmetric-four-fake-gaussian-lean/blob/main/paper/SymmetricFour.tex) and [the inversion-monotonicity paper](https://github.com/raqeraw1215/cluv-inversion-monotonicity-lean/blob/main/paper/main.tex) were inspected as layout references. Their mathematical content is unrelated to the present theorem.
