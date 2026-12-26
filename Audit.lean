import Misere
import Misere.Table2

/-! Public statements and transitive axiom dependencies of the project. -/

#print Misere.Move
#print Misere.L
#print Misere.X
#print Misere.Profile
#print Misere.Val
#print Misere.zeroPhase
#print Misere.Params.EvenBlock
#print Misere.Params.OddBlock
#print Misere.ExactOnset
#print Misere.Table.Entry
#print Misere.Table.toTail
#print Misere.Table.test

#check Misere.game_spec
#check Misere.lower_column
#check Misere.zero_column
#check Misere.Params.half_core_iff
#check Misere.Params.even_block
#check Misere.Params.odd_block
#check Misere.Params.odd_update
#check Misere.Params.paired
#check Misere.Params.core_phase
#check Misere.Params.column_phase
#check Misere.effective_period
#check Misere.eventual_periodicity
#check Misere.odd_word_periods
#check Misere.least_eventual_period
#check Misere.eventual_period_iff
#check Misere.unique_onset
#check Misere.window_iff
#check Misere.exact_window_iff
#check Misere.power_two_onset
#check Misere.Params.onset_iff
#check Misere.twice_odd_onset
#check Misere.twice_odd_log
#check Misere.onset_lower_bound
#check Misere.Table.test_sound
#check Misere.Table.row_04
#check Misere.Table.row_06
#check Misere.Table.row_08
#check Misere.Table.row_10
#check Misere.Table.row_12
#check Misere.Table.row_14
#check Misere.Table.row_16
#check Misere.Table.row_18
#check Misere.Table.row_20
#check Misere.Table.row_22
#check Misere.Table.row_24
#check Misere.Table.row_26
#check Misere.Table.row_28
#check Misere.Table.row_30

-- Misere/Game.lean
#print axioms Misere.move_lt
#print axioms Misere.L_iff
#print axioms Misere.game_spec
#print axioms Misere.terminal
#print axioms Misere.empty
#print axioms Misere.half_column
#print axioms Misere.halfRes_lt
#print axioms Misere.column_parity
#print axioms Misere.row_div
#print axioms Misere.row_sub
#print axioms Misere.column_iff
#print axioms Misere.even_column_iff
#print axioms Misere.separated
#print axioms Misere.odd_column

-- Misere/Columns.lean
#print axioms Misere.mod_six_cases
#print axioms Misere.val_iff
#print axioms Misere.Val.pos
#print axioms Misere.Val.even
#print axioms Misere.Val.halve
#print axioms Misere.Val.add
#print axioms Misere.halfRes_val
#print axioms Misere.lower_column
#print axioms Misere.profile_late
#print axioms Misere.zero_column

-- Misere/Core.lean
#print axioms Misere.Params.q_pos
#print axioms Misere.Params.d_pos
#print axioms Misere.Params.b_pos
#print axioms Misere.Params.a_pos
#print axioms Misere.Params.d_eq
#print axioms Misere.Params.val_a
#print axioms Misere.Params.even_a
#print axioms Misere.Params.d_dvd_a
#print axioms Misere.Params.of_even
#print axioms Misere.Params.residue_lt
#print axioms Misere.Params.classify
#print axioms Misere.Params.T_val
#print axioms Misere.Params.T_double
#print axioms Misere.Params.T_pos
#print axioms Misere.Params.T_zero
#print axioms Misere.Params.Y_separated
#print axioms Misere.Params.half_eq
#print axioms Misere.Params.numerator_even
#print axioms Misere.Params.half_same
#print axioms Misere.Params.half_other
#print axioms Misere.Params.half_core_iff
#print axioms Misere.Params.half_loss
#print axioms Misere.Params.Y_iff

-- Misere/Transitions.lean
#print axioms Misere.Params.even_block
#print axioms Misere.Params.odd_block

-- Misere/Dynamics.lean
#print axioms Misere.Params.transition
#print axioms Misere.Params.odd_update
#print axioms Misere.Params.paired
#print axioms Misere.Params.latch
#print axioms Misere.Params.phase_lt
#print axioms Misere.Params.block_phase
#print axioms Misere.Params.fixed_phase

-- Misere/Orbits.lean
#print axioms Misere.Params.iter_pos
#print axioms Misere.Params.cycle
#print axioms Misere.Params.iter_mod
#print axioms Misere.Params.reach

-- Misere/Stability.lean
#print axioms Misere.tick_add_one
#print axioms Misere.tick_zero
#print axioms Misere.tick_succ
#print axioms Misere.le_tick
#print axioms Misere.Params.weight_bounds
#print axioms Misere.Params.weight_half
#print axioms Misere.Params.cross_reachable
#print axioms Misere.Params.seed_bounded
#print axioms Misere.Params.detects
#print axioms Misere.Params.propagate
#print axioms Misere.Params.stays_on
#print axioms Misere.Params.on_step
#print axioms Misere.Params.propagate_on
#print axioms Misere.Params.horizon_ge
#print axioms Misere.Params.seeded_on
#print axioms Misere.Params.stable_iff
#print axioms Misere.Params.core_phase

-- Misere/Period.lean
#print axioms Misere.Params.column_phase
#print axioms Misere.Params.row_period
#print axioms Misere.Params.bound_eq
#print axioms Misere.Params.period_from
#print axioms Misere.effective_period
#print axioms Misere.periodic_even
#print axioms Misere.eventual_periodicity

-- Misere/Minimality.lean
#print axioms Misere.odd_heap
#print axioms Misere.odd_word
#print axioms Misere.odd_word_periods
#print axioms Misere.even_period_dvd
#print axioms Misere.half_shift
#print axioms Misere.multiple_wins
#print axioms Misere.no_odd_period
#print axioms Misere.period_dvd
#print axioms Misere.least_eventual_period

-- Misere/Certificate.lean
#print axioms Misere.window_iff
#print axioms Misere.PeriodFrom.mul
#print axioms Misere.PeriodFrom.transfer
#print axioms Misere.exact_of_last
#print axioms Misere.exact_window
#print axioms Misere.exact_window_iff

-- Misere/Powers.lean
#print axioms Misere.profile_tail
#print axioms Misere.Params.a_eq
#print axioms Misere.Params.q_le_a
#print axioms Misere.Params.last_val
#print axioms Misere.Params.last_jump
#print axioms Misere.Params.lower_bound
#print axioms Misere.Params.lower_settled
#print axioms Misere.Params.exact_power
#print axioms Misere.power_two_onset

-- Misere/Times.lean
#print axioms Misere.Params.first_unique
#print axioms Misere.Params.start_min
#print axioms Misere.Params.start_unique
#print axioms Misere.Params.seed_next
#print axioms Misere.Params.times_exist
#print axioms Misere.Params.first_step
#print axioms Misere.Params.start_cross_on
#print axioms Misere.Params.start_cross_off
#print axioms Misere.Params.start_from_initial
#print axioms Misere.Params.start_same

-- Misere/Onset.lean
#print axioms Misere.Params.candidate_bad
#print axioms Misere.Params.phase_from_start
#print axioms Misere.Params.off_phase
#print axioms Misere.Params.onset_iff

-- Misere/TwiceOdd.lean
#print axioms Misere.Val.unique
#print axioms Misere.row_zero
#print axioms Misere.delay_range
#print axioms Misere.Params.unit_q
#print axioms Misere.Params.unit_d
#print axioms Misere.Params.odd_zero
#print axioms Misere.Params.odd_not_one
#print axioms Misere.Params.even_one
#print axioms Misere.Params.even_one_val
#print axioms Misere.Params.never_two
#print axioms Misere.Params.even_initial
#print axioms Misere.Params.odd_initial
#print axioms Misere.Params.never_five
#print axioms Misere.Params.even_always
#print axioms Misere.Params.row_after
#print axioms Misere.Params.copy_odd
#print axioms Misere.Params.odd_delay
#print axioms Misere.Params.odd_last

-- Misere/TwiceOddOnset.lean
#print axioms Misere.delay_pos
#print axioms Misere.delay_bounds
#print axioms Misere.dominant_delay
#print axioms Misere.Params.twice_jump
#print axioms Misere.Params.odd_tail
#print axioms Misere.Params.twice_tail
#print axioms Misere.Params.exact_twice
#print axioms Misere.twice_odd_onset
#print axioms Misere.twice_odd_log
#print axioms Misere.onset_lower_bound

-- Misere.lean
#print axioms Misere.eventual_period_iff
#print axioms Misere.unique_onset

-- Misere/Finite.lean
#print axioms Misere.Table.valid_at
#print axioms Misere.Table.valid_sound
#print axioms Misere.Table.diff_congr
#print axioms Misere.Table.tail_shift
#print axioms Misere.Table.part_bit
#print axioms Misere.Table.test_sound

-- Misere/Table2.lean
#print axioms Misere.Table.row_04
#print axioms Misere.Table.row_06
#print axioms Misere.Table.row_08
#print axioms Misere.Table.row_10
#print axioms Misere.Table.row_12
#print axioms Misere.Table.row_14
#print axioms Misere.Table.row_16
#print axioms Misere.Table.row_18
#print axioms Misere.Table.row_20
#print axioms Misere.Table.row_22
#print axioms Misere.Table.row_24
#print axioms Misere.Table.row_26
#print axioms Misere.Table.row_28
#print axioms Misere.Table.row_30
