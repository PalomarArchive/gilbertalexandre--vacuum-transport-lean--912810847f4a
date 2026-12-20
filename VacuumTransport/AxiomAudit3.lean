module

public import VacuumTransport.Defs
public import VacuumTransport.ActionHessian
public import VacuumTransport.ProjectedRicci
public import VacuumTransport.SubprincipalIdeal
public import VacuumTransport.Counterexamples
public import VacuumTransport.MultiscaleLimits
public import VacuumTransport.GeneralLorentzian
public import VacuumTransport.TorusWard
public import VacuumTransport.LocalizationAndCutoffs
public import VacuumTransport.SeparatedSubprincipal
public import VacuumTransport.CotangentAndMain
public import VacuumTransport.LpAndDiagonalCollar
public import VacuumTransport.EinsteinExpansion
public import VacuumTransport.EinsteinExpansionCubic
public import VacuumTransport.EinsteinM2
public import VacuumTransport.ShrinkingBallConcrete
public import VacuumTransport.HarmonicAnalysis
public import VacuumTransport.HarmonicAnalysis.Commutators
public import VacuumTransport.HarmonicAnalysis.CaplocTrilinear
public import VacuumTransport.HarmonicAnalysis.ConcreteM12M19
public import VacuumTransport.HarmonicAnalysis.ConcreteM19AndCollar
public import VacuumTransport.HarmonicAnalysis.M7Commutator
public import VacuumTransport.HarmonicAnalysis.M7Paraproduct
public import VacuumTransport.HarmonicAnalysis.CapPartition
public import VacuumTransport.HarmonicAnalysis.HomogeneousCapM13
public import VacuumTransport.HarmonicAnalysis.FullBonyM7
public import VacuumTransport.HarmonicAnalysis.SquareVecComplete
public import VacuumTransport.HarmonicAnalysis.BonyCommutatorComplete
public import VacuumTransport.Microlocal
public import VacuumTransport.Microlocal.GaugeFreeStress
public import VacuumTransport.Microlocal.TwoVariationsM8
public import VacuumTransport.Microlocal.PlaneWaveWitness
public import VacuumTransport.CoordinateEinsteinM6M8
public import VacuumTransport.FidelityRepairs
public import VacuumTransport.AntipodalAndEL

/-!
# Complete axiom audit (VacuumTransport, shard 3/3)

Every exported `theorem` and `lemma` in this library is checked with `#guard_msgs in #print axioms`
to ensure it depends only on a subset of Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

public section

/-! ### `VacuumTransport/ShrinkingBallConcrete.lean` -/

/--
info: 'VacuumTransport.abs_latTheta_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.abs_latTheta_le_one
/--
info: 'VacuumTransport.latTheta_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.latTheta_eq_zero
/--
info: 'VacuumTransport.abs_lt_one_of_latTheta_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.abs_lt_one_of_latTheta_ne_zero
/--
info: 'VacuumTransport.hasCompactSupport_latTheta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasCompactSupport_latTheta
/--
info: 'VacuumTransport.exists_lipschitz_latTheta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_lipschitz_latTheta
/--
info: 'VacuumTransport.lipschitzWith_latTheta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lipschitzWith_latTheta
/--
info: 'VacuumTransport.sum_latTheta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_latTheta
/--
info: 'VacuumTransport.card_latBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.card_latBox
/--
info: 'VacuumTransport.mem_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mem_cell
/--
info: 'VacuumTransport.measurableSet_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurableSet_cell
/--
info: 'VacuumTransport.isClosed_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isClosed_cell
/--
info: 'VacuumTransport.volume_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_cell
/--
info: 'VacuumTransport.contDiff_latBump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_latBump
/--
info: 'VacuumTransport.latBump_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.latBump_nonneg
/--
info: 'VacuumTransport.latBump_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.latBump_le_one
/--
info: 'VacuumTransport.abs_latBump_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.abs_latBump_le_one
/--
info: 'VacuumTransport.mem_cell_of_latBump_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mem_cell_of_latBump_ne_zero
/--
info: 'VacuumTransport.latBump_eq_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.latBump_eq_zero_of_notMem
/--
info: 'VacuumTransport.sum_latBump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_latBump
/--
info: 'VacuumTransport.abs_prod_sub_prod_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.abs_prod_sub_prod_le
/--
info: 'VacuumTransport.latLip_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.latLip_nonneg
/--
info: 'VacuumTransport.abs_latBump_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.abs_latBump_sub_le
/--
info: 'VacuumTransport.lipschitzWith_latBump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lipschitzWith_latBump
/--
info: 'VacuumTransport.norm_fderiv_latBump_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_fderiv_latBump_le
/--
info: 'VacuumTransport.card_filter_mem_cell_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.card_filter_mem_cell_le
/--
info: 'VacuumTransport.sum_setLIntegral_cell_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_setLIntegral_cell_le
/--
info: 'VacuumTransport.measurable_gradPow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_gradPow
/--
info: 'VacuumTransport.sum_cellEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_cellEnergy_le
/--
info: 'VacuumTransport.setLIntegral_cube_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.setLIntegral_cube_le
/--
info: 'VacuumTransport.bad_const_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bad_const_eq
/--
info: 'VacuumTransport.bad_cells_cubic_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bad_cells_cubic_le
/--
info: 'VacuumTransport.tendsto_bad_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_bad_const
/--
info: 'VacuumTransport.lintegral_comp_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_comp_affine
/--
info: 'VacuumTransport.abs_rescaled_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.abs_rescaled_le
/--
info: 'VacuumTransport.norm_fderiv_bump_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_fderiv_bump_mul_le
/--
info: 'VacuumTransport.norm_fderiv_rescaled_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_fderiv_rescaled_le
/--
info: 'VacuumTransport.good_cell_grad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.good_cell_grad_le
/--
info: 'VacuumTransport.good_cell_grad_le'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.good_cell_grad_le'
/--
info: 'VacuumTransport.rescaled_uniformly_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rescaled_uniformly_small
/--
info: 'VacuumTransport.sum_latBump_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_latBump_cover
/--
info: 'VacuumTransport.latN_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.latN_mul_le
/--
info: 'VacuumTransport.liftIdx_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.liftIdx_encode
/--
info: 'VacuumTransport.liftIdx_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.liftIdx_cases
/--
info: 'VacuumTransport.sum_latJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_latJ
/--
info: 'VacuumTransport.mem_latJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mem_latJ
/--
info: 'VacuumTransport.one_le_ballEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.one_le_ballEnergy
/--
info: 'VacuumTransport.pow_mul_ballEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pow_mul_ballEnergy
/--
info: 'VacuumTransport.ballEnergy_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ballEnergy_le_iff
/--
info: 'VacuumTransport.ConcreteShrinkingBall.volume_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ConcreteShrinkingBall.volume_budget
/--
info: 'VacuumTransport.ConcreteShrinkingBall.energy_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ConcreteShrinkingBall.energy_sum_le
/--
info: 'VacuumTransport.ConcreteShrinkingBall.good_ball_rescaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ConcreteShrinkingBall.good_ball_rescaled
/--
info: 'VacuumTransport.frozenPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frozenPoint_mem
/--
info: 'VacuumTransport.frozenPoint_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frozenPoint_of_mem
/--
info: 'VacuumTransport.ConcreteShrinkingBall.cubic_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ConcreteShrinkingBall.cubic_tendsto_zero
/--
info: 'VacuumTransport.contDiff_fieldBump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_fieldBump
/--
info: 'VacuumTransport.witnessMp_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.witnessMp_ne_top
/--
info: 'VacuumTransport.differentiable_witnessField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.differentiable_witnessField
/--
info: 'VacuumTransport.abs_witnessField_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.abs_witnessField_le
/--
info: 'VacuumTransport.witness_grad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.witness_grad_le
/--
info: 'VacuumTransport.witness_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.witness_flat
/--
info: 'VacuumTransport.exists_concreteShrinkingBall_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_concreteShrinkingBall_witness
/-! ### `VacuumTransport/SubprincipalIdeal.lean` -/

/--
info: 'VacuumTransport.subprincipal_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.subprincipal_hasDerivAt
/--
info: 'VacuumTransport.subprincipal_null_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.subprincipal_null_pairing
/--
info: 'VacuumTransport.subprincipal_mod_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.subprincipal_mod_gauge
/--
info: 'VacuumTransport.exch_mixed_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exch_mixed_even
/--
info: 'VacuumTransport.exch_mixed_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exch_mixed_odd
/--
info: 'VacuumTransport.mixed_even_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mixed_even_vanishes
/--
info: 'VacuumTransport.lvec_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvec_skew
/--
info: 'VacuumTransport.lvec_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvec_self
/--
info: 'VacuumTransport.contr_lvar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_lvar
/--
info: 'VacuumTransport.trb_lvar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_lvar
/--
info: 'VacuumTransport.lvar_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvar_isSymm
/--
info: 'VacuumTransport.ipb_lvar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_lvar
/--
info: 'VacuumTransport.lorentz_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lorentz_invariance
/--
info: 'VacuumTransport.lorentz_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lorentz_identity
/--
info: 'VacuumTransport.frob_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frob_add_left
/--
info: 'VacuumTransport.frob_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frob_smul_left
/--
info: 'VacuumTransport.frob_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frob_add_right
/--
info: 'VacuumTransport.frob_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frob_smul_right
/--
info: 'VacuumTransport.lvar_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvar_add_left
/--
info: 'VacuumTransport.lvar_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvar_smul_left
/--
info: 'VacuumTransport.lvar_add_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvar_add_U
/--
info: 'VacuumTransport.lvar_smul_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvar_smul_U
/--
info: 'VacuumTransport.Phi_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Phi_add
/--
info: 'VacuumTransport.Phi_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Phi_smul
/--
info: 'VacuumTransport.Yof_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Yof_add
/--
info: 'VacuumTransport.Yof_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Yof_smul
/--
info: 'VacuumTransport.isTrilinear_frob_lvar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_frob_lvar
/--
info: 'VacuumTransport.contrn_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrn_add
/--
info: 'VacuumTransport.contrn_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrn_smul
/--
info: 'VacuumTransport.psi_mem_ideal_of_bdot_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.psi_mem_ideal_of_bdot_ne_zero
/--
info: 'VacuumTransport.psi_mem_ideal_of_qn_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.psi_mem_ideal_of_qn_ne_zero
/--
info: 'VacuumTransport.psi_mem_ideal_of_qe_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.psi_mem_ideal_of_qe_ne_zero
/--
info: 'VacuumTransport.pairing_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pairing_vanishes
/--
info: 'VacuumTransport.offdiag_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.offdiag_vanishes
/-! ### `VacuumTransport/TorusWard/Fourier.lean` -/

/--
info: 'VacuumTransport.freq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.freq_add
/--
info: 'VacuumTransport.freq_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.freq_neg
/--
info: 'VacuumTransport.freq_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.freq_sub
/--
info: 'VacuumTransport.freq_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.freq_triangle
/--
info: 'VacuumTransport.PcoreI_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_zero_left
/--
info: 'VacuumTransport.PcoreI_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_zero_right
/--
info: 'VacuumTransport.PformI_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PformI_sum_left
/--
info: 'VacuumTransport.ellI_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ellI_zero
/--
info: 'VacuumTransport.sum_reindex_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_reindex_triangle
/--
info: 'VacuumTransport.fourier_ward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_ward
/-! ### `VacuumTransport/TorusWard/Stress.lean` -/

/--
info: 'VacuumTransport.sum4_pair_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum4_pair_swap
/--
info: 'VacuumTransport.PhiC_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PhiC_symm
/--
info: 'VacuumTransport.PhiC_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PhiC_add_left
/--
info: 'VacuumTransport.PhiC_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PhiC_add_right
/--
info: 'VacuumTransport.PhiC_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PhiC_zero_right
/--
info: 'VacuumTransport.PhiC_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PhiC_sum_right
/--
info: 'VacuumTransport.PhiC_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PhiC_mul_right
/--
info: 'VacuumTransport.PhiC_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PhiC_outer
/--
info: 'VacuumTransport.PhiC_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PhiC_deriv
/--
info: 'VacuumTransport.lagr_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lagr_add
/--
info: 'VacuumTransport.deriv_lagr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.deriv_lagr
/--
info: 'VacuumTransport.stress_divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.stress_divergence
/--
info: 'VacuumTransport.probe_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.probe_variation
/--
info: 'VacuumTransport.coefB_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.coefB_symm
/--
info: 'VacuumTransport.BformI_add_ξ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BformI_add_ξ
/--
info: 'VacuumTransport.BformI_smul_ξ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BformI_smul_ξ
/--
info: 'VacuumTransport.BformI_add_ζ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BformI_add_ζ
/--
info: 'VacuumTransport.BformI_smul_ζ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BformI_smul_ζ
/--
info: 'VacuumTransport.BformI_add_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BformI_add_U
/--
info: 'VacuumTransport.BformI_smul_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BformI_smul_U
/--
info: 'VacuumTransport.BformI_add_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BformI_add_W
/--
info: 'VacuumTransport.BformI_smul_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BformI_smul_W
/--
info: 'VacuumTransport.vec_eq_sum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vec_eq_sum_single
/--
info: 'VacuumTransport.mat_eq_sum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mat_eq_sum_single
/--
info: 'VacuumTransport.sum_of_additive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_of_additive
/--
info: 'VacuumTransport.BformI_eq_coef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BformI_eq_coef
/--
info: 'VacuumTransport.lagrSymbol_coefB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lagrSymbol_coefB
/--
info: 'VacuumTransport.null_stress_symbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.null_stress_symbol
/--
info: 'VacuumTransport.null_stress_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.null_stress_nonneg
/-! ### `VacuumTransport/TorusWard/Ward.lean` -/

/--
info: 'VacuumTransport.ipb2I_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb2I_neg_left
/--
info: 'VacuumTransport.ipb2I_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb2I_neg_right
/--
info: 'VacuumTransport.ipb2I_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb2I_swap
/--
info: 'VacuumTransport.ipb2I_eq_frob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb2I_eq_frob
/--
info: 'VacuumTransport.ipb2I_mulG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb2I_mulG
/--
info: 'VacuumTransport.ipbI_vecMulVec_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_vecMulVec_left
/--
info: 'VacuumTransport.ipbI_symI_left'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_symI_left'
/--
info: 'VacuumTransport.contrI_mul3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_mul3
/--
info: 'VacuumTransport.cubI_symI_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubI_symI_H
/--
info: 'VacuumTransport.cubI_symI_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubI_symI_U
/--
info: 'VacuumTransport.cubI_symI_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubI_symI_W
/--
info: 'VacuumTransport.ipb2I_mulG_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb2I_mulG_right
/--
info: 'VacuumTransport.torus_ward_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.torus_ward_core
/--
info: 'VacuumTransport.torus_ward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.torus_ward
/--
info: 'VacuumTransport.dBformI_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dBformI_diag
/--
info: 'VacuumTransport.hasDerivAt_metricBform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_metricBform
