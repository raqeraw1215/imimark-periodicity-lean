# Proof and implementation audit

Checked 26 December 2026. See the [one-page record](proof_audit_report.pdf), [obligation map](PROOF_SKELETON.md) and [reproduction instructions](../README.md).

## What the verification establishes

A clean package rebuild and a fresh kernel replay both succeeded. The logical starting point is [`Misere.game_spec`](../Misere/Game.lean). The [axiom output](../logs/axioms.log) prints the game, the Boolean recurrence, the two block structures and the quantified endpoints. The [replay log](../logs/replay.log) lists every module included.

* Every one of the 18 project modules was rebuilt from source after clearing the package build directory. The nine pinned external repositories retained their compiled caches. Their checked-out revisions and tracked-file status are recorded in [versions.txt](../logs/versions.txt).
* The audit covers all 172 public theorems. Of these, 1 has no dependencies on axioms, 11 use only `propext`, 36 use `propext` and `Quot.sound`, and 124 use those two and `Classical.choice`. No branch of the universal proof requires a custom axiom, an externally asserted transition, an unproved result, or a native-evaluation oracle.
* The replay checked 812 project declarations at trust level zero over an external import base. It rejected unexpected partial, unsafe and axiom declarations and checked the collected declarations for proof placeholders. Lean generated three partial runtime implementations for `L`, `Table.diff` and `Table.valid`. The logical declarations replayed without these implementations. This is a second use of the Lean kernel, with the pinned external libraries as trusted imports.
* Mathematical verification is distinct from human review and priority assessment. The external reviewer backend in the proof-review workflow was unavailable. No cross-model verdict or independent human referee report is asserted. The structural proof inventory records statements and dependencies. Neither the inventory nor a model's opinion serves as an axiom.

## Risks examined

| Risk | Consequence if overlooked | Resolution and evidence |
|---|---|---|
| No-move convention | An empty conjunction would classify a terminal heap as losing. | `game_spec` requires nonempty moves before quantifying over them. `empty` and `terminal` are separate consequences. |
| Strict early cutoff | Passing from one layer to another can introduce an extra loss near the switch. | The induction handles both parities and the case $K_0=1$. The two rows $2m,2m+1$ read the input loss at $m$. |
| Implicit assumption of convergence | Treating the neighbor as already periodic would make the cycle argument circular. | `even_block` and `odd_block` take only parity and time hypotheses. Their proofs expand the game equations. `paired` is proved before stabilization. |
| Seed at a parity change too early | A first true state in $[q,2q)$ need not be permanent. | A positive path, including a full circuit if needed, delivers a true state after $2q$. Only then is permanence used. |
| Odd shifts | Restricting to odd heaps only controls even shifts. | `half_shift` and `no_odd_period` treat the remaining possibility using a multiple of $3a$. |
| Earliest period versus earliest onset | A larger period could appear to work from an earlier heap. | `PeriodFrom.transfer` moves both heaps by a common multiple of the earlier positive period. `ExactOnset` excludes **every** earlier positive period. |
| Missing a late change | A finite interval of equal values is insufficient without an induction. | The finite test compares heaps separated by $6a$. The halving options then differ by $3a$. `window_iff` proves exactly how much to check. |
| Exception-count ambiguity | A discrepancy with the next translate can differ from a discrepancy with the eventual phase. | Each Lean table entry proves both statistics using `Table.diff`. `Table.tail_shift` verifies the second comparison offset. |

## Counterexample attempts and boundary cases

The [two numerical implementations](../checks/game.py) were compared on the initial move sets including zero, odd heaps below the step, positive even heaps below the step, and both subtraction boundaries. The general checks then evaluated all 256 even steps through 512. They inspected the first 4,096 rows of every column, 7,519,694 even-index and 7,346,382 odd-index core blocks, and a complete certificate window for each proposed onset. The [summary](../checks/summary.txt) and [CSV data](../checks/periods.csv) give the exact ranges. No counterexample to a proposed structural formula appeared in this survey.

* At $a=2$ the preperiod is zero, so the lower bound requires $a\ge4$. At $a=4$ and $a=6$ the universal lower bound is attained.
* At $a=8$, the six next-shift discrepancies and the nine final-pattern discrepancies are unequal. This rules out using the two counts interchangeably.
* At $a=12$ the only nonzero cycle is inactive. At $a=36$ an active and an inactive cycle coexist. Thus all core columns need not have the same final phase.
* At $a=44$, scanning 5,000 rows finds its final observed mismatch at 134,976. The actual last mismatch is 270,128. This invalidates the short-scan heuristic, with no effect on the inductive certificate.
* At $a=236$ direct evaluation of 371,195,146 heaps confirmed the predicted onset 185,596,865. This case tests a long delay between the first and permanent true marker.
* In the twice-odd formula, $b=3$ gives the switch time zero. The proof treats the row-one outcome at the only positive even index explicitly. For ties at larger $b$, maximizing the residue after the time is required. The Python implementation compared the times with the closed formula for 1,000 odd values of $b$.

## Scope of the computational claims

The fourteen rows in [Table2.lean](../Misere/Table2.lean) are mathematical statements about the actual game. A hypothetical incorrect supplied word would first have to pass every recurrence equation. Strong induction in `Table.valid_sound` ensures uniqueness on the tested prefix. The window lemma proves agreement for all later heaps. The survey beyond these 14 rows, the browser interface, the typesetting and the Python program text are outside the formal proof. The density assertion in the manuscript is the elementary count of one loss per column in every three tail rows.

The [prior-art note](../PRIOR_ART.md) distinguishes this result from the existing normal-play work. The record documents the project checks. It does not constitute a journal submission or a priority claim.
