# Proof obligations and correspondence with Lean

Line numbers refer to [main.tex](main.tex). The sections below follow proof dependencies. The two main statements appear before their supporting lemmas. All Lean names start with `Misere.`. For economy, names of results in the `Params` namespace are given below without that prefix when the file makes the namespace clear.

## Domains, quantifiers and dependencies

* **Game.** The domain of $L_a$ is the nonnegative integers. Its Boolean value indicates that the next player loses. The paper writes each bit as 0 or 1. Every move goes to a smaller heap. The nonempty-option requirement applies before any conjunction over successors.
* **Parameters.** Throughout the principal statements $a\ge4$ is even, $a=2^s b$, $b$ is positive and odd, $s\ge1$, $d=2^s$ and $q=d/2$. In Lean, `Params.t` equals $s-1$. A layer index such as $t=\nu_2(r)$ is a separate variable. `Val t r` is equivalent to $2^t\mid r$ and $2^{t+1}\nmid r$. Its witness precludes $r=0$.
* **Rows.** The index $r$ ranges over $[0,a)$ and the core index $u$ over $[0,b)$. Both $k$ and $i$ range over the nonnegative integers. Negative row numbers in the paper signify absent moves. Lean instead guards each subtraction. $T$ acts on the finite type `Fin b`.
* **States.** $X_r(k),Y_u(k),A_u(i)$ and $p_j$ are bits. In Lean each is a proposition asserting that the corresponding Boolean is true. A phase is a residue in $\{0,1,2\}$. First and final times are integer indices at least $q$ on an active nonzero cycle. The switch time in §9.2 may equal zero.
* **Scope.** The period assertion has order $\forall a\;\exists N\;\forall n\ge N$. The bound simultaneously covers all residues of that $a$. For each positive eventual shift $p$ its own threshold is allowed. The density statement is for fixed $a$ as the number of heaps counted tends to infinity. No limit is exchanged with the parameter $a$.

The dependency order is game → columns → lower layers and column zero → core halving → six-row transitions → paired updates and finite orbits → stabilization → periodicity. Minimality uses odd columns and column zero. The finite window uses the game independently of the cycle calculation. The time rules use paired updates and stabilization. The closed forms use these results and separate boundary calculations. The finite table certificates depend on the window lemma. No arrow from a numerical example leads back to a general result.

## Game, layers and transitions

| ID | Obligation and its premises | Lines | Lean location |
|---|---|---|---|
| G1 | For all $a,n$, the Boolean is true iff there is a legal move and all options have false indicators. Validate decrease, empty heap and terminals. | 77–85 | [Game](../Misere/Game.lean) · `move_lt`, `game_spec`, `terminal`, `empty` |
| G2 | For even $a$ and $r<a$, show exact row division, guarded subtraction and the two halving cases, including $k=0$. | 138–165 | [Game](../Misere/Game.lean) · `row_div`, `row_sub`, `half_column`, `column_iff` |
| G3 | For every odd $r<a$, row 0 wins and row 1 loses. Deduce phase 1 by induction. Any loss excludes losses one or two rows later. | 138–145, 165–167 | [Game](../Misere/Game.lean) · `odd_column`, `separated`, `column_iff` |
| L1 | With $t<s$ and $t>0$, both input residues have valuation $t-1$. The step is divisible by $2^{t+1}$. | 171–187 | [Columns](../Misere/Columns.lean) · `val_iff`, `halfRes_val` |
| L2 | For $m=K_{t-1}$ the odd-layer list ends at $2m-2$, allowing $m=1$. For even $t\ge2$ the first two rows are blocked and the list ends at $2m-3$. The rows $2m,2m+1$ both read losing input $m$. Verify the strict cutoff and the new phase starting at $2m+2$. | 189–211 | [Columns](../Misere/Columns.lean) · private `profile_step`, `lower_column`, `profile_late` |
| L3 | Separate row zero. For every positive selected row check both possible halving columns. The input at odd rows has valuation $s-1$. | 224–244 | [Columns](../Misere/Columns.lean) · private `zero_step`, `zero_column` |
| C1 | Factor the step and partition residues. Verify that $T$ inverts doubling and fixes zero. A legal halving reads $T(u)$ precisely when $k,u$ have equal parity. The other valuation is $s-1$. | 248–262 | [Core](../Misere/Core.lean) · `of_even`, `classify`, `T`, `T_double`, `half_core_iff`, `half_loss` |
| C2 | For all $i\ge q$, the earliest row used is $6i-4\ge2$ and its half-row is at least $3q-2$. Compute all six offsets and updates separately for even and odd $u$ using exclusion of adjacent input losses. | 264–315 | [Transitions](../Misere/Transitions.lean) · `even_block`, `odd_block` |
| C3 | Reduce the two uncertain entries to $\neg B\land\neg A$ and $B\land A$. Each equal consecutive state pair fixes the block. | 318–325 | [Dynamics](../Misere/Dynamics.lean) · `block_phase`, `fixed_phase` |

## Cycles, periods and exact timing

| ID | Obligation and its premises | Lines | Lean location |
|---|---|---|---|
| S1 | For every $i\ge q$, the update at $2i+1$ copies the input unless a parity change permits retention. The next update can neither create nor erase a one. | 329–353 | [Dynamics](../Misere/Dynamics.lean) · `odd_update`, `paired`, `latch` |
| S2 | Each nonzero orbit returns in at most $b-1$ steps. From any chosen point take a positive path even for a seed at that point. The same-parity weight halves until a parity change. | 380–398 | [Orbits](../Misere/Orbits.lean) · `cycle`, `reach`. [Stability](../Misere/Stability.lean) · `weight_half`, `cross_reachable` |
| S3 | Inactive cycles stay false by simultaneous strong induction. A seed on an active cycle propagates first as a single true value, then permanently after a parity change. Check $i_0\in[q,2q]$, $l\ge1$, $2^j<b$ and $l\le b-1$. | 356–404 | [Stability](../Misere/Stability.lean) · `seed_bounded`, `detects`, `propagate`, `stays_on`, `propagate_on`, `stable_iff` |
| S4 | Every column has exactly one losing phase from $6R$ on, giving the common heap bound $6Ra$. Counting full periods gives the density corollary. | 95–102, 407–415 | [Period](../Misere/Period.lean) · `column_phase`, `effective_period`, `eventual_periodicity`. Density is a direct count in the paper. |
| M1 | For $a=2c$ the odd word has one rising edge per $3c$. Every eventual shift of that word preserves the edge. Deduce $3a\mid p$ for every even eventual shift. | 419–432 | [Minimality](../Misere/Minimality.lean) · `odd_word`, `odd_word_periods`, `even_period_dvd` |
| M2 | For odd $p$ use $2p$, deduce $s=1$ and a half-period residue, and translate an arbitrarily large odd loss to a multiple of $3a$. | 433–439 | [Minimality](../Misere/Minimality.lean) · `half_shift`, `multiple_wins`, `no_odd_period`, `least_eventual_period` |
| M3 | Translate a pair by the same multiple of any positive period from $N$ to show that every eventual shift works from $N$. | 441–452 | [Certificate](../Misere/Certificate.lean) · `PeriodFrom.transfer`. [Root](../Misere.lean) · `unique_onset` |
| T1 | Active-cycle first times are obtained from local seeds or the next input. Final times have four cases according to parity change and the initial run. A seed and a parity-changing edge provide the respective starting points. | 458–499 | [Times](../Misere/Times.lean) · `times_exist`, `first_step`, `start_cross_on`, `start_cross_off`, `start_from_initial`, `start_same` |
| T2 | A final rise at $m>q$ yields the candidate at row $6m+1$ and phase 1 beyond it. All other columns have settled by $6(q+1)$. The scan and the states through $2q$ fit in $(12q+5)a$ heaps. | 501–529 | [Onset](../Misere/Onset.lean) · `candidate_bad`, `phase_from_start`, `off_phase`, `onset_iff` |
| T3 | At $n\ge J$ put $m=n-3a$. For a subtraction target $x$, both $x,x+3a$ are in $[N,n)$. Compare $m$ with $m+6a$ and invoke the induction hypothesis also at $m$ and, when needed, $m/2$. | 533–554 | [Certificate](../Misere/Certificate.lean) · `window_iff`, `exact_window_iff` |

## Closed formulas and computations

| ID | Obligation and its premises | Lines | Lean location |
|---|---|---|---|
| F1 | If $q\ge2$, the extremal lower-layer mismatch has row $3q-5$ and residue $a-q$. For $b=1$ this gives the exact onset. | 560–572 | [Powers](../Misere/Powers.lean) · `last_jump`, `lower_settled`, `power_two_onset` |
| F2 | For $q=1$ calculate the initial rows, including zero. Rows 2 and 5 win in every core column. Prove persistence for even indices by simultaneous induction. | 576–611 | [TwiceOdd](../Misere/TwiceOdd.lean) · `row_zero`, `never_two`, `never_five`, `even_always` |
| F3 | For odd $u$ factor $b-u=2^j z$. The first even neighbor is $b-z$. Extend paired copying to input index zero when both endpoints are odd. Identify $M_u$ and the last mismatch also for $M_u=0$. | 614–643 | [TwiceOdd](../Misere/TwiceOdd.lean) · `copy_odd`, `odd_delay`, `odd_last` |
| F4 | Maximize delay, break ties by the residue, separately treat $b=3$, and deduce the universal lower bound. | 647–665 | [TwiceOddOnset](../Misere/TwiceOddOnset.lean) · `dominant_delay`, `twice_odd_log`, `onset_lower_bound` |
| V1 | Check every encoded heap, transfer the window and counts to the recursive game, and prove all fourteen displayed entries. | 697–741 | [Finite](../Misere/Finite.lean) · `valid_sound`, `tail_shift`, `test_sound`. [Table2](../Misere/Table2.lean) · `row_04` through `row_30` |
| V2 | Compare the timing method with the full direct window and record the cases $a=12,44,236$. The broad numerical survey is evidence for the implementation only. | 671–695, 723–730 | [Python](../checks/verify.py), [measurements](../checks/periods.csv) |
