module

public import VacuumTransport.ActionHessian
public import VacuumTransport.ProjectedRicci
public import VacuumTransport.SubprincipalIdeal
public import VacuumTransport.Counterexamples
public import VacuumTransport.MultiscaleLimits

/-!
# Axiom audit

Every exported theorem must depend only on `propext`, `Classical.choice` and `Quot.sound`
(no `sorryAx`, no `Lean.ofReduceBool`, no custom axioms). Each `#print axioms` is wrapped in
`#guard_msgs`, so `lake build` fails if the axiom set of any listed theorem ever changes.
-/

public section

open VacuumTransport

/-! ### Module 1: `ActionHessian` (M3)–(M5) -/

/--
info: 'VacuumTransport.Pop_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Pop_gauge
/--
info: 'VacuumTransport.Pform_gauge_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Pform_gauge_left
/--
info: 'VacuumTransport.Pform_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Pform_symm
/--
info: 'VacuumTransport.frob_Pop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms frob_Pop
/--
info: 'VacuumTransport.frob_Pop_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms frob_Pop_symm
/--
info: 'VacuumTransport.ipb_Pop_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ipb_Pop_symm
/--
info: 'VacuumTransport.Pform_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Pform_line
/--
info: 'VacuumTransport.hasDerivAt_Pform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_Pform
/--
info: 'VacuumTransport.dP_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dP_symm
/--
info: 'VacuumTransport.dP_neg_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dP_neg_base
/--
info: 'VacuumTransport.dP_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dP_gauge
/--
info: 'VacuumTransport.ggDensity_eq_half_Pform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ggDensity_eq_half_Pform
/--
info: 'VacuumTransport.Pop_eq_neg_raise_trRev_Ric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Pop_eq_neg_raise_trRev_Ric
/--
info: 'VacuumTransport.Ric_eq_neg_trRevInv_raise_Pop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ric_eq_neg_trRevInv_raise_Pop
/--
info: 'VacuumTransport.trRev_trRevInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms trRev_trRevInv
/--
info: 'VacuumTransport.trRevInv_trRev' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms trRevInv_trRev
/--
info: 'VacuumTransport.decomp_offcone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decomp_offcone
/--
info: 'VacuumTransport.kernel_offcone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kernel_offcone
/--
info: 'VacuumTransport.time_ne_zero_of_null' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms time_ne_zero_of_null
/--
info: 'VacuumTransport.Ucirc_trace_transverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ucirc_trace_transverse
/--
info: 'VacuumTransport.dP_null_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dP_null_kernel
/--
info: 'VacuumTransport.ipb_Ucirc_eq_sum_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ipb_Ucirc_eq_sum_sq
/--
info: 'VacuumTransport.ipb_Ucirc_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ipb_Ucirc_nonneg
/--
info: 'VacuumTransport.ipb_Ucirc_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ipb_Ucirc_eq_zero_iff
/--
info: 'VacuumTransport.kerParam_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kerParam_injective
/--
info: 'VacuumTransport.range_kerParam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms range_kerParam
/--
info: 'VacuumTransport.finrank_nullKernel4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_nullKernel4

/-! ### Module 2: `ProjectedRicci` (Steps 1, 2 and 4 of Prop. comparable) -/

/--
info: 'VacuumTransport.vRec_sym' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms vRec_sym
/--
info: 'VacuumTransport.Gproj_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gproj_gauge
/--
info: 'VacuumTransport.Gproj_idem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Gproj_idem
/--
info: 'VacuumTransport.Rproj_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rproj_gauge
/--
info: 'VacuumTransport.Rproj_idem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rproj_idem
/--
info: 'VacuumTransport.emv_Rproj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms emv_Rproj
/--
info: 'VacuumTransport.frob_Rproj_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms frob_Rproj_gauge
/--
info: 'VacuumTransport.Rproj_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rproj_eq_zero_iff
/--
info: 'VacuumTransport.projected_ricci' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms projected_ricci
/--
info: 'VacuumTransport.q_Rproj_eq_QL_Pop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms q_Rproj_eq_QL_Pop
/--
info: 'VacuumTransport.tendsto_q_Rproj_of_tendsto_Pop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_q_Rproj_of_tendsto_Pop
/--
info: 'VacuumTransport.null_triangle_collinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms null_triangle_collinear
/--
info: 'VacuumTransport.euler_homogeneous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms euler_homogeneous
/--
info: 'VacuumTransport.hasFDerivAt_odd_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_odd_neg
/--
info: 'VacuumTransport.antipodal_sum_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms antipodal_sum_zero
/--
info: 'VacuumTransport.antipodal_value_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms antipodal_value_zero
/--
info: 'VacuumTransport.antipodal_deriv_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms antipodal_deriv_zero
/--
info: 'VacuumTransport.antipodal_isBigO_plus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms antipodal_isBigO_plus
/--
info: 'VacuumTransport.antipodal_isBigO_minus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms antipodal_isBigO_minus

/-! ### Module 3: `SubprincipalIdeal` (M21) and Lemma offdiag -/

/--
info: 'VacuumTransport.subprincipal_hasDerivAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subprincipal_hasDerivAt
/--
info: 'VacuumTransport.subprincipal_null_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subprincipal_null_pairing
/--
info: 'VacuumTransport.subprincipal_mod_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subprincipal_mod_gauge
/--
info: 'VacuumTransport.exch_mixed_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exch_mixed_even
/--
info: 'VacuumTransport.exch_mixed_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exch_mixed_odd
/--
info: 'VacuumTransport.mixed_even_vanishes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mixed_even_vanishes
/--
info: 'VacuumTransport.lorentz_invariance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lorentz_invariance
/--
info: 'VacuumTransport.lorentz_identity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lorentz_identity
/--
info: 'VacuumTransport.psi_mem_ideal_of_bdot_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms psi_mem_ideal_of_bdot_ne_zero
/--
info: 'VacuumTransport.psi_mem_ideal_of_qn_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms psi_mem_ideal_of_qn_ne_zero
/--
info: 'VacuumTransport.psi_mem_ideal_of_qe_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms psi_mem_ideal_of_qe_ne_zero
/--
info: 'VacuumTransport.pairing_vanishes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pairing_vanishes
/--
info: 'VacuumTransport.offdiag_vanishes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms offdiag_vanishes

/-! ### Module 4: `Counterexamples` (Section 6.4) -/

/--
info: 'VacuumTransport.Control1.qb_e' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control1.qb_e
/--
info: 'VacuumTransport.Control1.qb_n' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control1.qb_n
/--
info: 'VacuumTransport.Control1.bdot_e_n' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control1.bdot_e_n
/--
info: 'VacuumTransport.Control1.Pop_e_H' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control1.Pop_e_H
/--
info: 'VacuumTransport.Control1.Pop_n_E' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control1.Pop_n_E
/--
info: 'VacuumTransport.Control1.beat_mixed_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control1.beat_mixed_pairing
/--
info: 'VacuumTransport.Control1.beat_psi_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control1.beat_psi_pairing
/--
info: 'VacuumTransport.Control1.beat_nonzero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control1.beat_nonzero
/--
info: 'VacuumTransport.Control1.Pop_shifted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control1.Pop_shifted
/--
info: 'VacuumTransport.Control1.normalized_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control1.normalized_bound
/--
info: 'VacuumTransport.Control1.unnormalized_entry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control1.unnormalized_entry
/--
info: 'VacuumTransport.Control1.control1_limits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control1.control1_limits
/--
info: 'VacuumTransport.Control2.Pop_c_W' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control2.Pop_c_W
/--
info: 'VacuumTransport.Control2.Pop_b0_W_entry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control2.Pop_b0_W_entry
/--
info: 'VacuumTransport.Control2.Pop_b0_W_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control2.Pop_b0_W_ne_zero
/--
info: 'VacuumTransport.Control2.Pop_b0_W_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control2.Pop_b0_W_linear
/--
info: 'VacuumTransport.Control3.H4_eq_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control3.H4_eq_coeff
/--
info: 'VacuumTransport.Control3.H4_kills_ideal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control3.H4_kills_ideal
/--
info: 'VacuumTransport.Control3.H4_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control3.H4_obstruction
/--
info: 'VacuumTransport.Control3.H4_obstruction_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Control3.H4_obstruction_ne_zero

/-! ### Module 5: `MultiscaleLimits` (order of limits only) -/

/--
info: 'VacuumTransport.holder_exponent_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms holder_exponent_threshold
/--
info: 'VacuumTransport.bad_exponent_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bad_exponent_neg
/--
info: 'VacuumTransport.holder_triple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms holder_triple
/--
info: 'VacuumTransport.cap_exponent_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cap_exponent_pos
/--
info: 'VacuumTransport.cap_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cap_count
/--
info: 'VacuumTransport.flat_cubic_tendsto_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms flat_cubic_tendsto_zero
/--
info: 'VacuumTransport.good_ball_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms good_ball_small
/--
info: 'VacuumTransport.cubic_tendsto_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cubic_tendsto_zero
