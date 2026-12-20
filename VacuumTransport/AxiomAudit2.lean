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
# Complete axiom audit (VacuumTransport, shard 2/3)

Every exported `theorem` and `lemma` in this library is checked with `#guard_msgs in #print axioms`
to ensure it depends only on a subset of Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

public section

/-! ### `VacuumTransport/HarmonicAnalysis/Commutators.lean` -/

/--
info: 'VacuumTransport.invL1_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.invL1_nonneg
/--
info: 'VacuumTransport.fourierInv_const_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourierInv_const_smul
/--
info: 'VacuumTransport.dyKernel_invSym_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dyKernel_invSym_eq
/--
info: 'VacuumTransport.integrable_fourierInv_invProfileS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_fourierInv_invProfileS
/--
info: 'VacuumTransport.integral_norm_invKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integral_norm_invKer
/--
info: 'VacuumTransport.eLpNorm_invKer_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_invKer_le
/--
info: 'VacuumTransport.sum_geom_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_geom_le_two
/--
info: 'VacuumTransport.eLpNorm_kconv_highInvKer_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_kconv_highInvKer_le
/--
info: 'VacuumTransport.M12_X1_highFreq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M12_X1_highFreq
/-! ### `VacuumTransport/HarmonicAnalysis/ConcreteM12M19.lean` -/

/--
info: 'VacuumTransport.norm_iteratedFDeriv_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_homogeneous
/--
info: 'VacuumTransport.mikhlinSymbol_of_homogeneous_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlinSymbol_of_homogeneous_zero
/--
info: 'VacuumTransport.homogeneous_zero_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.homogeneous_zero_Lp
/--
info: 'VacuumTransport.contDiffOn_rieszSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_rieszSym
/--
info: 'VacuumTransport.rieszSym_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rieszSym_homogeneous
/--
info: 'VacuumTransport.riesz_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.riesz_Lp
/--
info: 'VacuumTransport.MikhlinSymbol.comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.MikhlinSymbol.comp_smul
/--
info: 'VacuumTransport.mikhlin_dilate_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlin_dilate_Lp
/--
info: 'VacuumTransport.M20_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M20_band
/--
info: 'VacuumTransport.integrable_highInvKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_highInvKer
/--
info: 'VacuumTransport.two_zpow_neg_natCast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.two_zpow_neg_natCast
/--
info: 'VacuumTransport.eLpNorm_schwartz_eq_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_schwartz_eq_ofReal
/--
info: 'VacuumTransport.M12_concrete_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M12_concrete_tendsto_zero
/-! ### `VacuumTransport/HarmonicAnalysis/ConcreteM19AndCollar.lean` -/

/--
info: 'VacuumTransport.integrable_schwartz_translate_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_schwartz_translate_mul
/--
info: 'VacuumTransport.mem_sumSpace_of_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mem_sumSpace_of_two
/--
info: 'VacuumTransport.mem_sumSpace_of_q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mem_sumSpace_of_q
/--
info: 'VacuumTransport.integrable_of_mem_sumSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_of_mem_sumSpace
/--
info: 'VacuumTransport.capKer_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capKer_coe
/--
info: 'VacuumTransport.capRaw_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capRaw_add
/--
info: 'VacuumTransport.capRaw_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capRaw_smul
/--
info: 'VacuumTransport.capOperator_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capOperator_eq
/--
info: 'VacuumTransport.capOperator_isCapLinear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capOperator_isCapLinear
/--
info: 'VacuumTransport.aestronglyMeasurable_capRaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aestronglyMeasurable_capRaw
/--
info: 'VacuumTransport.capRaw_section' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capRaw_section
/--
info: 'VacuumTransport.eLpNorm_capRaw_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_capRaw_le
/--
info: 'VacuumTransport.capRaw_schwartz_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capRaw_schwartz_sq_le
/--
info: 'VacuumTransport.eLpNorm_capRaw_schwartz_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_capRaw_schwartz_two_le
/--
info: 'VacuumTransport.eLpNorm_capRaw_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_capRaw_two_le
/--
info: 'VacuumTransport.M13_capSum_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M13_capSum_concrete
/--
info: 'VacuumTransport.rpow_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rpow_three_eq
/--
info: 'VacuumTransport.eLpNorm_symbolOp_schwartz_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_symbolOp_schwartz_ne_top
/--
info: 'VacuumTransport.M13_capSum_concrete_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M13_capSum_concrete_finset
/--
info: 'VacuumTransport.card_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.card_rpow_le
/--
info: 'VacuumTransport.M13_family_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M13_family_bound
/--
info: 'VacuumTransport.ConcreteCollarData.Cq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ConcreteCollarData.Cq_nonneg
/--
info: 'VacuumTransport.ConcreteCollarData.collar_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ConcreteCollarData.collar_bound
/--
info: 'VacuumTransport.bumpSchwartz_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bumpSchwartz_apply
/--
info: 'VacuumTransport.norm_bumpSchwartz_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_bumpSchwartz_le
/--
info: 'VacuumTransport.support_bumpSchwartz_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.support_bumpSchwartz_subset
/--
info: 'VacuumTransport.symWBound_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symWBound_nonneg
/--
info: 'VacuumTransport.norm_iteratedFDeriv_symW_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_symW_le
/--
info: 'VacuumTransport.capW_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capW_eq_one
/--
info: 'VacuumTransport.eLpNorm_fourierInv_capW_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_fourierInv_capW_ne_top
/--
info: 'VacuumTransport.exists_concreteCollar_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_concreteCollar_witness
/--
info: 'VacuumTransport.eLpNorm_norm_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_norm_le_of_le
/--
info: 'VacuumTransport.mikhlinConst_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlinConst_nonneg'
/--
info: 'VacuumTransport.eLpNorm_angOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_angOp_le
/--
info: 'VacuumTransport.eLpNorm_bandOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_bandOp_le
/--
info: 'VacuumTransport.eLpNorm_commOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_commOp_le
/--
info: 'VacuumTransport.ofReal_mul_le_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ofReal_mul_le_ofReal
/--
info: 'VacuumTransport.ConcreteMixedData.exps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ConcreteMixedData.exps
/--
info: 'VacuumTransport.ConcreteMixedData.consts_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ConcreteMixedData.consts_nonneg
/--
info: 'VacuumTransport.ConcreteMixedData.K_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ConcreteMixedData.K_nonneg
/--
info: 'VacuumTransport.ConcreteMixedData.K_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ConcreteMixedData.K_ge
/--
info: 'VacuumTransport.M19_concrete_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M19_concrete_tendsto_zero
/--
info: 'VacuumTransport.exists_riesz_mikhlin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_riesz_mikhlin
/--
info: 'VacuumTransport.tendsto_eLpNorm_vanW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_eLpNorm_vanW
/--
info: 'VacuumTransport.hasCompactSupport_capW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasCompactSupport_capW
/--
info: 'VacuumTransport.exists_lipschitz_capW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_lipschitz_capW
/--
info: 'VacuumTransport.le_K₀W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.le_K₀W
/--
info: 'VacuumTransport.exists_concreteMixed_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_concreteMixed_witness
/-! ### `VacuumTransport/HarmonicAnalysis/FullBonyM7.lean` -/

/--
info: 'VacuumTransport.phiMaj_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.phiMaj_nonneg
/--
info: 'VacuumTransport.maj2Const_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.maj2Const_nonneg
/--
info: 'VacuumTransport.maj2_kernel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.maj2_kernel_bound
/--
info: 'VacuumTransport.phiL1_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.phiL1_nonneg
/--
info: 'VacuumTransport.phiMaj_eq_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.phiMaj_eq_rpow
/--
info: 'VacuumTransport.lintegral_phiMaj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_phiMaj
/--
info: 'VacuumTransport.maj3_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.maj3_pointwise
/--
info: 'VacuumTransport.maj3_lowpass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.maj3_lowpass
/--
info: 'VacuumTransport.maj4_kernel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.maj4_kernel_bound
/--
info: 'VacuumTransport.ccSchwartz_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ccSchwartz_apply
/--
info: 'VacuumTransport.realA_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.realA_coord
/--
info: 'VacuumTransport.commut_realA_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.commut_realA_coord
/--
info: 'VacuumTransport.continuous_commut_realA_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_commut_realA_coord
/--
info: 'VacuumTransport.m7_coord_symbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.m7_coord_symbol
/--
info: 'VacuumTransport.m7_coord_symbol_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.m7_coord_symbol_sandwich
/--
info: 'VacuumTransport.nonzero_odd_m7_commutator_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.nonzero_odd_m7_commutator_witness
/-! ### `VacuumTransport/HarmonicAnalysis/HomogeneousCapM13.lean` -/

/--
info: 'VacuumTransport.fourier_comp_clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_comp_clm
/--
info: 'VacuumTransport.symbolOp_comp_clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symbolOp_comp_clm
/--
info: 'VacuumTransport.symbolOp_one_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symbolOp_one_schwartz
/--
info: 'VacuumTransport.ldet_eq_of_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ldet_eq_of_adjoint
/--
info: 'VacuumTransport.symbolOp_comp_clm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symbolOp_comp_clm_eq
/--
info: 'VacuumTransport.symbolOp_linear_equiv_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symbolOp_linear_equiv_Lp
/--
info: 'VacuumTransport.czMarcConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czMarcConst_pos
/--
info: 'VacuumTransport.czLpConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czLpConst_pos
/--
info: 'VacuumTransport.mikhlinConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlinConst_pos
/--
info: 'VacuumTransport.MikhlinSymbol.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.MikhlinSymbol.mono
/--
info: 'VacuumTransport.MikhlinSymbol.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.MikhlinSymbol.mul
/--
info: 'VacuumTransport.MikhlinSymbol.sub_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.MikhlinSymbol.sub_of_contDiff
/--
info: 'VacuumTransport.capR_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capR_pos
/--
info: 'VacuumTransport.CapProfile.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.CapProfile.nonneg
/--
info: 'VacuumTransport.CapProfile.norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.CapProfile.norm_le
/--
info: 'VacuumTransport.capChart_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capChart_smul
/--
info: 'VacuumTransport.capSym_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capSym_smul
/--
info: 'VacuumTransport.norm_capSym_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_capSym_le
/--
info: 'VacuumTransport.isOpen_capFar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isOpen_capFar
/--
info: 'VacuumTransport.capChart_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capChart_eq
/--
info: 'VacuumTransport.capSym_eq_zero_of_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capSym_eq_zero_of_far
/--
info: 'VacuumTransport.capSym_eventuallyEq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capSym_eventuallyEq_zero
/--
info: 'VacuumTransport.mem_capFar_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mem_capFar_of_nonpos
/--
info: 'VacuumTransport.contDiffOn_capChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_capChart
/--
info: 'VacuumTransport.isOpen_capPos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isOpen_capPos
/--
info: 'VacuumTransport.contDiffOn_capSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_capSym
/--
info: 'VacuumTransport.measurable_capSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_capSym
/--
info: 'VacuumTransport.norm_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_e0
/--
info: 'VacuumTransport.capSym_rescale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capSym_rescale
/--
info: 'VacuumTransport.norm_sub_inner_smul_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_sub_inner_smul_sq
/--
info: 'VacuumTransport.isCompact_capK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isCompact_capK
/--
info: 'VacuumTransport.capK_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capK_subset
/--
info: 'VacuumTransport.mem_capK_of_not_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mem_capK_of_not_far
/--
info: 'VacuumTransport.exists_capChart_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_capChart_bound
/--
info: 'VacuumTransport.one_le_capD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.one_le_capD
/--
info: 'VacuumTransport.capMikhlin_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capMikhlin_pos
/--
info: 'VacuumTransport.mikhlinSymbol_capSym_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlinSymbol_capSym_one
/--
info: 'VacuumTransport.exists_isometry_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_isometry_e0
/--
info: 'VacuumTransport.CapProfile.comp_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.CapProfile.comp_isometry
/--
info: 'VacuumTransport.aniso_symm_selfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aniso_symm_selfAdjoint
/--
info: 'VacuumTransport.isometry_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isometry_adjoint
/--
info: 'VacuumTransport.symbolOp_transfer_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symbolOp_transfer_cap
/--
info: 'VacuumTransport.capSym_eq_rescaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capSym_eq_rescaled
/--
info: 'VacuumTransport.lemma18_uniform_cap_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lemma18_uniform_cap_multiplier
/--
info: 'VacuumTransport.capSym_one_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capSym_one_support
/--
info: 'VacuumTransport.capSym_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capSym_support
/--
info: 'VacuumTransport.truncA_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.truncA_pos
/--
info: 'VacuumTransport.contDiff_truncSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_truncSym
/--
info: 'VacuumTransport.mikhlinSymbol_truncSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlinSymbol_truncSym
/--
info: 'VacuumTransport.lpBumpS_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpBumpS_apply
/--
info: 'VacuumTransport.norm_truncSym_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_truncSym_le
/--
info: 'VacuumTransport.truncSym_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.truncSym_eq_zero_of_lt
/--
info: 'VacuumTransport.truncSym_eq_zero_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.truncSym_eq_zero_of_ge
/--
info: 'VacuumTransport.hasCompactSupport_truncSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasCompactSupport_truncSym
/--
info: 'VacuumTransport.truncSym_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.truncSym_eq_one
/--
info: 'VacuumTransport.tendsto_truncSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_truncSym
/--
info: 'VacuumTransport.capRescale_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capRescale_apply
/--
info: 'VacuumTransport.contDiff_capTrunc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_capTrunc
/--
info: 'VacuumTransport.hasCompactSupport_capTrunc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasCompactSupport_capTrunc
/--
info: 'VacuumTransport.capTruncS_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capTruncS_apply
/--
info: 'VacuumTransport.norm_capTrunc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_capTrunc_le
/--
info: 'VacuumTransport.eLpNorm_symbolOp_capTrunc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_symbolOp_capTrunc_le
/--
info: 'VacuumTransport.tendsto_symbolOp_capTrunc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_symbolOp_capTrunc
/--
info: 'VacuumTransport.eLpNorm_kconv_fourierInv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_kconv_fourierInv_le
/--
info: 'VacuumTransport.aestronglyMeasurable_of_sections' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aestronglyMeasurable_of_sections
/--
info: 'VacuumTransport.eLpNorm_capRaw_le_of_sections' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_capRaw_le_of_sections
/--
info: 'VacuumTransport.capOperator_schwartz_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capOperator_schwartz_eq
/--
info: 'VacuumTransport.M13_eLpNorm_of_Lq_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M13_eLpNorm_of_Lq_bound
/--
info: 'VacuumTransport.prop19_homogeneous_M13_eLpNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.prop19_homogeneous_M13_eLpNorm
/--
info: 'VacuumTransport.prop19_homogeneous_M13_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.prop19_homogeneous_M13_sum
/--
info: 'VacuumTransport.prop19_homogeneous_M13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.prop19_homogeneous_M13
/--
info: 'VacuumTransport.kconv_fourierInv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kconv_fourierInv_eq
/--
info: 'VacuumTransport.mikhlin_fourierInv_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlin_fourierInv_Lp
/--
info: 'VacuumTransport.one_le_m' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.one_le_m
/--
info: 'VacuumTransport.dirCov_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dirCov_smul
/--
info: 'VacuumTransport.nsq_dirCov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.nsq_dirCov
/--
info: 'VacuumTransport.contDiff_toCov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_toCov
/--
info: 'VacuumTransport.contDiffAt_dirCov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffAt_dirCov
/--
info: 'VacuumTransport.measurable_dirCov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_dirCov
/--
info: 'VacuumTransport.vRec_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vRec_apply
/--
info: 'VacuumTransport.contDiffAt_vRec_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffAt_vRec_apply
/--
info: 'VacuumTransport.QL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.QL_apply
/--
info: 'VacuumTransport.contDiffAt_QL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffAt_QL_apply
/--
info: 'VacuumTransport.mikhlinSymbol_QL_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlinSymbol_QL_entry
/--
info: 'VacuumTransport.continuous_Pop_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_Pop_apply
/--
info: 'VacuumTransport.norm_dirCov_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_dirCov_le
/--
info: 'VacuumTransport.exists_bound_Pop_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_bound_Pop_entry
/--
info: 'VacuumTransport.measurable_matEntry_Pop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_matEntry_Pop
/--
info: 'VacuumTransport.matEntry_qR_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.matEntry_qR_eq
/--
info: 'VacuumTransport.fourierInv_finsetSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourierInv_finsetSum
/--
info: 'VacuumTransport.aestronglyMeasurable_of_contDiffOn_compl_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aestronglyMeasurable_of_contDiffOn_compl_zero
/--
info: 'VacuumTransport.norm_matEntry_QL_ae_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_matEntry_QL_ae_le
/--
info: 'VacuumTransport.projected_ricci_operator_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.projected_ricci_operator_Lp
/--
info: 'VacuumTransport.norm_iteratedFDeriv_comp_smul_le'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_comp_smul_le'
/--
info: 'VacuumTransport.norm_iteratedFDeriv_le_of_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_le_of_vanishing
/--
info: 'VacuumTransport.vanConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vanConst_pos
/--
info: 'VacuumTransport.capProfile_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capProfile_vanishing
/--
info: 'VacuumTransport.lemma18_vanishing_cap_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lemma18_vanishing_cap_gain
/--
info: 'VacuumTransport.capSym_capProf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capSym_capProf
/--
info: 'VacuumTransport.capProfile_capProf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capProfile_capProf
/--
info: 'VacuumTransport.rpow_neg_dim_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rpow_neg_dim_eq
/--
info: 'VacuumTransport.exists_delta_cap_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_delta_cap_partition
/--
info: 'VacuumTransport.prop19_homogeneous_M13_cap_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.prop19_homogeneous_M13_cap_partition
/-! ### `VacuumTransport/HarmonicAnalysis/Interpolation.lean` -/

/--
info: 'VacuumTransport.lintegral_Ioo_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_Ioo_rpow
/--
info: 'VacuumTransport.lintegral_Ioi_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_Ioi_rpow
/--
info: 'VacuumTransport.lintegral_Ioo_deriv_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_Ioo_deriv_rpow
/--
info: 'VacuumTransport.rpow_eq_lintegral_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rpow_eq_lintegral_indicator
/--
info: 'VacuumTransport.lintegral_rpow_eq_lintegral_distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_rpow_eq_lintegral_distribution
/--
info: 'VacuumTransport.truncAbove_add_truncBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.truncAbove_add_truncBelow
/--
info: 'VacuumTransport.aestronglyMeasurable_truncAbove' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aestronglyMeasurable_truncAbove
/--
info: 'VacuumTransport.aestronglyMeasurable_truncBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aestronglyMeasurable_truncBelow
/--
info: 'VacuumTransport.eLpNormEssSup_truncBelow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNormEssSup_truncBelow_le
/--
info: 'VacuumTransport.enorm_truncAbove_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_truncAbove_rpow
/--
info: 'VacuumTransport.enorm_truncBelow_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_truncBelow_rpow
/--
info: 'VacuumTransport.measurable_bigKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_bigKernel
/--
info: 'VacuumTransport.measurable_smallKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_smallKernel
/--
info: 'VacuumTransport.lintegral_kernel_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_kernel_swap
/--
info: 'VacuumTransport.lintegral_bigKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_bigKernel
/--
info: 'VacuumTransport.lintegral_smallKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_smallKernel
/--
info: 'VacuumTransport.rpow_split_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rpow_split_aux
/--
info: 'VacuumTransport.lintegral_ofReal_mul_norm_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_ofReal_mul_norm_rpow
/--
info: 'VacuumTransport.distribution_le_of_linfty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.distribution_le_of_linfty
/--
info: 'VacuumTransport.weight_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.weight_identity
/--
info: 'VacuumTransport.distribution_big_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.distribution_big_mul_le
/--
info: 'VacuumTransport.marcinkiewicz_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.marcinkiewicz_top
/--
info: 'VacuumTransport.distribution_small_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.distribution_small_mul_le
/--
info: 'VacuumTransport.distribution_le_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.distribution_le_add
/--
info: 'VacuumTransport.marcinkiewicz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.marcinkiewicz
/--
info: 'VacuumTransport.theta_eq_of_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.theta_eq_of_inv
/--
info: 'VacuumTransport.optimal_height_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.optimal_height_identity
/--
info: 'VacuumTransport.marcinkiewicz_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.marcinkiewicz_interpolation
/--
info: 'VacuumTransport.weakTypeBound_of_lintegral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.weakTypeBound_of_lintegral_le
/--
info: 'VacuumTransport.eLpNorm_rpow_eq_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_rpow_eq_lintegral
/--
info: 'VacuumTransport.eLpNorm_le_of_lintegral_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_le_of_lintegral_rpow_le
/--
info: 'VacuumTransport.lintegral_rpow_le_of_eLpNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_rpow_le_of_eLpNorm_le
/--
info: 'VacuumTransport.hlMaximal_weakTypeBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximal_weakTypeBound
/--
info: 'VacuumTransport.hlMaximal_aeSubadditive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximal_aeSubadditive
/--
info: 'VacuumTransport.hlMaximal_linftyBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximal_linftyBound
/--
info: 'VacuumTransport.hlMaximal_Lp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximal_Lp_bound
/--
info: 'VacuumTransport.hlMaximal_Lp_bound_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximal_Lp_bound_euclidean
/--
info: 'VacuumTransport.hadamard_three_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hadamard_three_lines
/--
info: 'VacuumTransport.capInterpConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capInterpConst_pos
/--
info: 'VacuumTransport.M13_eLpNorm_le_of_endpoint_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M13_eLpNorm_le_of_endpoint_bounds
/--
info: 'VacuumTransport.M13_capSum_le_of_endpoint_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M13_capSum_le_of_endpoint_bounds
/-! ### `VacuumTransport/HarmonicAnalysis/LittlewoodPaley.lean` -/

/--
info: 'VacuumTransport.mikhlinSymbol_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlinSymbol_one
/--
info: 'VacuumTransport.rad_norm_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rad_norm_le_one
/--
info: 'VacuumTransport.lp_square_le_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lp_square_le_finset
/--
info: 'VacuumTransport.integrable_lpKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_lpKer
/--
info: 'VacuumTransport.aestronglyMeasurable_lpDelta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aestronglyMeasurable_lpDelta
/--
info: 'VacuumTransport.ofReal_sqrt_sum_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ofReal_sqrt_sum_rpow
/--
info: 'VacuumTransport.tendsto_sum_Icc_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_sum_Icc_tsum
/--
info: 'VacuumTransport.lintegral_lpSquare_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_lpSquare_le
/--
info: 'VacuumTransport.lpPsi_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpPsi_neg
/--
info: 'VacuumTransport.lpSym_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpSym_neg
/--
info: 'VacuumTransport.lpDelta_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpDelta_schwartz
/--
info: 'VacuumTransport.fourier_lpDelta_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_lpDelta_schwartz
/--
info: 'VacuumTransport.continuous_lpDelta_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_lpDelta_schwartz
/--
info: 'VacuumTransport.memLp_lpDelta_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.memLp_lpDelta_schwartz
/--
info: 'VacuumTransport.integral_lpDelta_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integral_lpDelta_mul
/--
info: 'VacuumTransport.lpPsi_ne_zero_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpPsi_ne_zero_bounds
/--
info: 'VacuumTransport.lpSym_mul_fattened' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpSym_mul_fattened
/--
info: 'VacuumTransport.integrable_fourier_mul_fourierInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_fourier_mul_fourierInv
/--
info: 'VacuumTransport.integrable_lpSym_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_lpSym_mul
/--
info: 'VacuumTransport.continuous_lpSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_lpSym
/--
info: 'VacuumTransport.norm_lpSym_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_lpSym_le
/--
info: 'VacuumTransport.integral_lpDelta_mul_lpDeltaT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integral_lpDelta_mul_lpDeltaT
/--
info: 'VacuumTransport.tendsto_sum_integral_lpDelta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_sum_integral_lpDelta
/--
info: 'VacuumTransport.norm_lpDeltaT_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_lpDeltaT_sq_le
/--
info: 'VacuumTransport.sum_fattened_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_fattened_le
/--
info: 'VacuumTransport.enorm_sum_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_sum_mul_le
/--
info: 'VacuumTransport.enorm_sum_integral_lpDelta_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_sum_integral_lpDelta_le
/--
info: 'VacuumTransport.enorm_integral_mul_le_lpSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_integral_mul_le_lpSquare
/--
info: 'VacuumTransport.eLpNorm_le_lpSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_le_lpSquare
/--
info: 'VacuumTransport.littlewood_paley_square_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.littlewood_paley_square_equiv
/-! ### `VacuumTransport/HarmonicAnalysis/M7Commutator.lean` -/

/--
info: 'VacuumTransport.setLIntegral_ball_le_hlMaximal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.setLIntegral_ball_le_hlMaximal
/--
info: 'VacuumTransport.commut_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.commut_sandwich
/--
info: 'VacuumTransport.eLpNorm_mul_le_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_mul_le_of_bound
/--
info: 'VacuumTransport.CommutatorEstimate.sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.CommutatorEstimate.sandwich
/--
info: 'VacuumTransport.lintegral_mul_le_eLpNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_mul_le_eLpNorm
/--
info: 'VacuumTransport.pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pairing_le
/--
info: 'VacuumTransport.tendsto_pairing_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_pairing_zero
/-! ### `VacuumTransport/HarmonicAnalysis/M7Paraproduct.lean` -/

/--
info: 'VacuumTransport.closedBall_ae_eq_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.closedBall_ae_eq_ball
/--
info: 'VacuumTransport.setLIntegral_radial_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.setLIntegral_radial_le
/--
info: 'VacuumTransport.ofReal_mul_eq_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ofReal_mul_eq_lintegral
/--
info: 'VacuumTransport.lintegral_radial_mul_le_hlMaximal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_radial_mul_le_hlMaximal
/--
info: 'VacuumTransport.setLIntegral_ball_comp_homothety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.setLIntegral_ball_comp_homothety
/--
info: 'VacuumTransport.enorm_sub_le_lintegral_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_sub_le_lintegral_fderiv
/--
info: 'VacuumTransport.setLIntegral_ball_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.setLIntegral_ball_sub_le
/--
info: 'VacuumTransport.hajlasz_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hajlasz_pointwise
/--
info: 'VacuumTransport.inner_coordDir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.inner_coordDir
/--
info: 'VacuumTransport.dj_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dj_apply
/--
info: 'VacuumTransport.fourier_lineDeriv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_lineDeriv_apply
/--
info: 'VacuumTransport.fourierInv_fourier_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourierInv_fourier_schwartz
/--
info: 'VacuumTransport.symbolOp_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symbolOp_congr
/--
info: 'VacuumTransport.symbolOp_lineDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symbolOp_lineDeriv
/--
info: 'VacuumTransport.symbolOp_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symbolOp_const_mul
/--
info: 'VacuumTransport.sum_symbolOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_symbolOp
/--
info: 'VacuumTransport.continuous_fourierInv_of_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_fourierInv_of_integrable
/--
info: 'VacuumTransport.integrable_mul_fourier_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_mul_fourier_schwartz
/--
info: 'VacuumTransport.annCut_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.annCut_eq_one
/--
info: 'VacuumTransport.annCut_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.annCut_eq_zero
/--
info: 'VacuumTransport.contDiff_annCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_annCut
/--
info: 'VacuumTransport.hasCompactSupport_annCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasCompactSupport_annCut
/--
info: 'VacuumTransport.schwA_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.schwA_pos
/--
info: 'VacuumTransport.mikhlinSymbol_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlinSymbol_schwartz
/--
info: 'VacuumTransport.eLpNorm_symbolOp_dilate_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_symbolOp_dilate_le
/--
info: 'VacuumTransport.annCut_inv_smul_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.annCut_inv_smul_eq_one
/--
info: 'VacuumTransport.contDiff_bernFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_bernFun
/--
info: 'VacuumTransport.hasCompactSupport_bernFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasCompactSupport_bernFun
/--
info: 'VacuumTransport.dj_eq_symbolOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dj_eq_symbolOp
/--
info: 'VacuumTransport.bernstein_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bernstein_annulus
/--
info: 'VacuumTransport.sum_sq_eq_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_sq_eq_norm_sq
/--
info: 'VacuumTransport.contDiff_revFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_revFun
/--
info: 'VacuumTransport.hasCompactSupport_revFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasCompactSupport_revFun
/--
info: 'VacuumTransport.sum_revSym_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_revSym_mul
/--
info: 'VacuumTransport.norm_revSym_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_revSym_le
/--
info: 'VacuumTransport.eq_sum_symbolOp_dj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eq_sum_symbolOp_dj
/--
info: 'VacuumTransport.reverse_bernstein_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.reverse_bernstein_annulus
/--
info: 'VacuumTransport.a₁_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.a₁_zero
/--
info: 'VacuumTransport.contDiffOn_muSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_muSym
/--
info: 'VacuumTransport.muSym_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.muSym_homogeneous
/--
info: 'VacuumTransport.sum_muSym_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_muSym_mul
/--
info: 'VacuumTransport.exists_bound_muSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_bound_muSym
/--
info: 'VacuumTransport.aestronglyMeasurable_muSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aestronglyMeasurable_muSym
/--
info: 'VacuumTransport.integrable_muSym_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_muSym_fourier
/--
info: 'VacuumTransport.opA_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.opA_eq_sum
/--
info: 'VacuumTransport.continuous_opA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_opA
/--
info: 'VacuumTransport.opA_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.opA_Lp
/--
info: 'VacuumTransport.norm_dj_le_gradNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_dj_le_gradNorm
/--
info: 'VacuumTransport.eLpNorm_dj_le_gradNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_dj_le_gradNorm
/--
info: 'VacuumTransport.eLpNorm_complexify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_complexify
/--
info: 'VacuumTransport.dj_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dj_mul
/--
info: 'VacuumTransport.holderTriple_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.holderTriple_ofReal
/--
info: 'VacuumTransport.eLpNorm_mul_le_holder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_mul_le_holder
/--
info: 'VacuumTransport.m7_mikhlinConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.m7_mikhlinConst_nonneg
/--
info: 'VacuumTransport.m7_commutator_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.m7_commutator_bound
/--
info: 'VacuumTransport.rpow_half_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rpow_half_sq
/--
info: 'VacuumTransport.measurable_convMaj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_convMaj
/--
info: 'VacuumTransport.convMaj_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.convMaj_sq_le
/--
info: 'VacuumTransport.lintegral_tsum_convMaj_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_tsum_convMaj_mul_le
/--
info: 'VacuumTransport.tsum_convMaj_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tsum_convMaj_sq_le
/--
info: 'VacuumTransport.hlMaximal_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximal_one_le
/--
info: 'VacuumTransport.lintegral_sqFun_convMaj_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_sqFun_convMaj_le_two
/--
info: 'VacuumTransport.rpow_eq_mul_rpow_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rpow_eq_mul_rpow_sub_one
/--
info: 'VacuumTransport.le_rpow_of_le_mul_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.le_rpow_of_le_mul_rpow
/--
info: 'VacuumTransport.lintegral_sqFun_convMaj_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_sqFun_convMaj_le
/--
info: 'VacuumTransport.enorm_integral_conv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_integral_conv_le
/--
info: 'VacuumTransport.lintegral_sqFun_radial_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_sqFun_radial_le
/-! ### `VacuumTransport/HarmonicAnalysis/Maximal.lean` -/

/--
info: 'VacuumTransport.measure_ball_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measure_ball_ne_zero
/--
info: 'VacuumTransport.measure_ball_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measure_ball_ne_top
/--
info: 'VacuumTransport.measure_ball_eq_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measure_ball_eq_of_pos
/--
info: 'VacuumTransport.measure_ball_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measure_ball_mul
/--
info: 'VacuumTransport.mul_measure_ball_le_of_lt_ballAvg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mul_measure_ball_le_of_lt_ballAvg
/--
info: 'VacuumTransport.iUnion_ball_shrink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.iUnion_ball_shrink
/--
info: 'VacuumTransport.monotone_ball_shrink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.monotone_ball_shrink
/--
info: 'VacuumTransport.lowerSemicontinuous_ballAvg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lowerSemicontinuous_ballAvg
/--
info: 'VacuumTransport.lowerSemicontinuous_hlMaximal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lowerSemicontinuous_hlMaximal
/--
info: 'VacuumTransport.measurable_hlMaximal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_hlMaximal
/--
info: 'VacuumTransport.isOpen_setOf_lt_hlMaximal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isOpen_setOf_lt_hlMaximal
/--
info: 'VacuumTransport.ballAvg_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ballAvg_add_le
/--
info: 'VacuumTransport.hlMaximal_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximal_add_le
/--
info: 'VacuumTransport.ballAvg_le_eLpNormEssSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ballAvg_le_eLpNormEssSup
/--
info: 'VacuumTransport.hlMaximal_le_eLpNormEssSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximal_le_eLpNormEssSup
/--
info: 'VacuumTransport.eLpNorm_hlMaximal_top_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_hlMaximal_top_le
/--
info: 'VacuumTransport.hlMaximal_weak_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximal_weak_compact
/--
info: 'VacuumTransport.hlMaximal_weak_one_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximal_weak_one_one
/--
info: 'VacuumTransport.hlMaximal_le_hlMaximalUnc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximal_le_hlMaximalUnc
/--
info: 'VacuumTransport.hlMaximalUnc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximalUnc_le
/--
info: 'VacuumTransport.hlMaximal_weak_one_one_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximal_weak_one_one_euclidean
/-! ### `VacuumTransport/HarmonicAnalysis/MikhlinLittlewoodPaley.lean` -/

/--
info: 'VacuumTransport.contDiff_lpPsi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_lpPsi
/--
info: 'VacuumTransport.lpBump_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpBump_eq_one
/--
info: 'VacuumTransport.lpBump_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpBump_eq_zero
/--
info: 'VacuumTransport.norm_two_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_two_smul
/--
info: 'VacuumTransport.lpPsi_eq_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpPsi_eq_zero_of_le
/--
info: 'VacuumTransport.lpPsi_eq_zero_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpPsi_eq_zero_of_ge
/--
info: 'VacuumTransport.support_lpPsi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.support_lpPsi
/--
info: 'VacuumTransport.lpPsi_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpPsi_mem_Icc
/--
info: 'VacuumTransport.norm_zpow_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_zpow_smul
/--
info: 'VacuumTransport.lpPsi_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpPsi_dyadic
/--
info: 'VacuumTransport.lp_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lp_partition
/--
info: 'VacuumTransport.rad_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rad_mul_self
/--
info: 'VacuumTransport.abs_rad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.abs_rad
/--
info: 'VacuumTransport.radAvg_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.radAvg_mono
/--
info: 'VacuumTransport.radAvg_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.radAvg_nonneg
/--
info: 'VacuumTransport.radAvg_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.radAvg_add
/--
info: 'VacuumTransport.radAvg_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.radAvg_const_mul
/--
info: 'VacuumTransport.radAvg_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.radAvg_sum
/--
info: 'VacuumTransport.card_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.card_signs
/--
info: 'VacuumTransport.radAvg_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.radAvg_const
/--
info: 'VacuumTransport.radAvg_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.radAvg_prod
/--
info: 'VacuumTransport.radAvg_rad_mul_rad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.radAvg_rad_mul_rad
/--
info: 'VacuumTransport.radAvg_radSum_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.radAvg_radSum_sq
/--
info: 'VacuumTransport.radAvg_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.radAvg_exp_le
/--
info: 'VacuumTransport.rpow_le_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rpow_le_mul_exp
/--
info: 'VacuumTransport.khinUpConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.khinUpConst_pos
/--
info: 'VacuumTransport.khintchine_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.khintchine_upper
/--
info: 'VacuumTransport.khintchine_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.khintchine_lower
/--
info: 'VacuumTransport.khintchine_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.khintchine_inequality
/--
info: 'VacuumTransport.ldet_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ldet_pos
/--
info: 'VacuumTransport.map_volume_clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.map_volume_clm
/--
info: 'VacuumTransport.lintegral_comp_clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_comp_clm
/--
info: 'VacuumTransport.integral_comp_clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integral_comp_clm
/--
info: 'VacuumTransport.quasiMeasurePreserving_clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.quasiMeasurePreserving_clm
/--
info: 'VacuumTransport.eLpNorm_comp_clm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_comp_clm
/--
info: 'VacuumTransport.lintegral_kdil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_kdil
/--
info: 'VacuumTransport.integrable_kdil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_kdil
/--
info: 'VacuumTransport.kconv_kdil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kconv_kdil
/--
info: 'VacuumTransport.eLpNorm_kconv_kdil_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_kconv_kdil_le
/--
info: 'VacuumTransport.anisoD_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.anisoD_ne_zero
/--
info: 'VacuumTransport.aniso_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aniso_apply
/--
info: 'VacuumTransport.aniso_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aniso_symm_apply
/--
info: 'VacuumTransport.inner_aniso_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.inner_aniso_comm
/--
info: 'VacuumTransport.lintegral_anisoKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_anisoKernel
/--
info: 'VacuumTransport.caploc_uniform_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.caploc_uniform_Lp
/--
info: 'VacuumTransport.caploc_Lp_of_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.caploc_Lp_of_Lp
/--
info: 'VacuumTransport.norm_le_norm_aniso_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_le_norm_aniso_symm
/--
info: 'VacuumTransport.norm_anisoKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_anisoKernel_le
/--
info: 'VacuumTransport.fourier_anisoKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_anisoKernel
/--
info: 'VacuumTransport.caploc_schwartz_symbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.caploc_schwartz_symbol
/--
info: 'VacuumTransport.lintegral_comp_smul_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_comp_smul_euclidean
/--
info: 'VacuumTransport.czJ_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czJ_lt_top
/--
info: 'VacuumTransport.czSmoothConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czSmoothConst_nonneg
/--
info: 'VacuumTransport.hormanderCondition_of_czSmooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hormanderCondition_of_czSmooth
/--
info: 'VacuumTransport.mikhlin_kernel_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlin_kernel_Lp
/--
info: 'VacuumTransport.khinLowConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.khinLowConst_nonneg
/--
info: 'VacuumTransport.khintchine_lower_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.khintchine_lower_complex
/--
info: 'VacuumTransport.integrable_signedKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_signedKernel
/--
info: 'VacuumTransport.kconv_signedKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kconv_signedKernel
/--
info: 'VacuumTransport.czMarcConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czMarcConst_nonneg
/--
info: 'VacuumTransport.czLpConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czLpConst_nonneg
/--
info: 'VacuumTransport.littlewood_paley_square_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.littlewood_paley_square_le
/-! ### `VacuumTransport/HarmonicAnalysis/MikhlinSymbol.lean` -/

/--
info: 'VacuumTransport.integral_pow_mul_norm_iteratedFDeriv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integral_pow_mul_norm_iteratedFDeriv_le
/--
info: 'VacuumTransport.hasCompactSupport_of_support_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasCompactSupport_of_support_subset_closedBall
/--
info: 'VacuumTransport.integrable_pow_mul_norm_iteratedFDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_pow_mul_norm_iteratedFDeriv
/--
info: 'VacuumTransport.pow_mul_norm_iteratedFDeriv_fourierInv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pow_mul_norm_iteratedFDeriv_fourierInv_le
/--
info: 'VacuumTransport.contDiff_lpPsiC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_lpPsiC
/--
info: 'VacuumTransport.lpPsiC_eq_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpPsiC_eq_zero_of_le
/--
info: 'VacuumTransport.lpPsiC_eq_zero_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpPsiC_eq_zero_of_ge
/--
info: 'VacuumTransport.norm_lpPsiC_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_lpPsiC_le_one
/--
info: 'VacuumTransport.exists_lpPsiC_deriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_lpPsiC_deriv_bound
/--
info: 'VacuumTransport.psiBound_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.psiBound_nonneg
/--
info: 'VacuumTransport.norm_iteratedFDeriv_lpPsiC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_lpPsiC_le
/--
info: 'VacuumTransport.dyPiece_eq_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dyPiece_eq_zero_of_le
/--
info: 'VacuumTransport.support_dyPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.support_dyPiece
/--
info: 'VacuumTransport.dyPiece_eventuallyEq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dyPiece_eventuallyEq_zero
/--
info: 'VacuumTransport.contDiffOn_comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_comp_smul
/--
info: 'VacuumTransport.contDiff_dyPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_dyPiece
/--
info: 'VacuumTransport.norm_iteratedFDeriv_comp_smul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_comp_smul_le
/--
info: 'VacuumTransport.norm_iteratedFDeriv_dyPiece_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_dyPiece_le
/--
info: 'VacuumTransport.dySymbol_eq_dyPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dySymbol_eq_dyPiece
/--
info: 'VacuumTransport.fourierInv_comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourierInv_comp_smul
/--
info: 'VacuumTransport.dyKernel_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dyKernel_eq
/--
info: 'VacuumTransport.fdConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fdConst_nonneg
/--
info: 'VacuumTransport.one_add_pow_le_two_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.one_add_pow_le_two_pow_mul
/--
info: 'VacuumTransport.one_add_pow_mul_norm_iteratedFDeriv_fourierInv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.one_add_pow_mul_norm_iteratedFDeriv_fourierInv_le
/--
info: 'VacuumTransport.dyKernelConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dyKernelConst_nonneg
/--
info: 'VacuumTransport.one_add_pow_mul_norm_iteratedFDeriv_dyPiece_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.one_add_pow_mul_norm_iteratedFDeriv_dyPiece_le
/--
info: 'VacuumTransport.differentiable_fourierInv_dyPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.differentiable_fourierInv_dyPiece
/--
info: 'VacuumTransport.norm_dyKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_dyKernel_le
/--
info: 'VacuumTransport.norm_ge_of_mem_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_ge_of_mem_segment
/--
info: 'VacuumTransport.norm_dyKernel_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_dyKernel_sub_le
/--
info: 'VacuumTransport.sum_half_pow_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_half_pow_le_two
/--
info: 'VacuumTransport.frac_le_self_and_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frac_le_self_and_inv
/--
info: 'VacuumTransport.sum_dyadic_decay_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_dyadic_decay_le
/--
info: 'VacuumTransport.mikhlinSmoothConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlinSmoothConst_nonneg
/--
info: 'VacuumTransport.czSmooth_dyKernelSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czSmooth_dyKernelSum
/--
info: 'VacuumTransport.eLpNorm_fourier_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_fourier_two
/--
info: 'VacuumTransport.kconv_schwartz_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kconv_schwartz_eq
/--
info: 'VacuumTransport.fourier_kconv_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_kconv_schwartz
/--
info: 'VacuumTransport.eLpNorm_kconv_schwartz_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_kconv_schwartz_le
/--
info: 'VacuumTransport.eLpNorm_kconv_le_of_fourier_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_kconv_le_of_fourier_bound
/--
info: 'VacuumTransport.contDiff_dySymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_dySymbol
/--
info: 'VacuumTransport.support_dySymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.support_dySymbol
/--
info: 'VacuumTransport.schwartz_sum_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.schwartz_sum_apply
/--
info: 'VacuumTransport.dySumS_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dySumS_apply
/--
info: 'VacuumTransport.dyKernelSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dyKernelSum_eq
/--
info: 'VacuumTransport.integrable_dyKernelSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_dyKernelSum
/--
info: 'VacuumTransport.lpPsiC_dyadic_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpPsiC_dyadic_eq_zero
/--
info: 'VacuumTransport.norm_dySum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_dySum_le
/--
info: 'VacuumTransport.eLpNorm_kconv_dyKernelSum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_kconv_dyKernelSum_le
/--
info: 'VacuumTransport.mikhlin_dyKernelSum_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlin_dyKernelSum_Lp
/--
info: 'VacuumTransport.czWeakConst_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czWeakConst_mul
/--
info: 'VacuumTransport.czMarcConst_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czMarcConst_mul
/--
info: 'VacuumTransport.czLpConstLow_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czLpConstLow_mul
/--
info: 'VacuumTransport.czLpConst_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czLpConst_mul
/--
info: 'VacuumTransport.czLpConst_mikhlin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czLpConst_mikhlin
/--
info: 'VacuumTransport.kconv_dyKernelSum_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kconv_dyKernelSum_schwartz
/--
info: 'VacuumTransport.tendsto_lpPsiC_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_lpPsiC_partial
/--
info: 'VacuumTransport.tendsto_kconv_dyKernelSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_kconv_dyKernelSum
/--
info: 'VacuumTransport.mikhlin_multiplier_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mikhlin_multiplier_Lp
/-! ### `VacuumTransport/HarmonicAnalysis/RieszThorin.lean` -/

/--
info: 'VacuumTransport.exists_simpleFunc_norm_le_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_simpleFunc_norm_le_tendsto
/--
info: 'VacuumTransport.enorm_integral_mul_le_of_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_integral_mul_le_of_simple
/--
info: 'VacuumTransport.measurable_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_phase
/--
info: 'VacuumTransport.norm_phase_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_phase_le
/--
info: 'VacuumTransport.mul_conj_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mul_conj_phase
/--
info: 'VacuumTransport.measurableSet_exhaust' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurableSet_exhaust
/--
info: 'VacuumTransport.measure_exhaust_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measure_exhaust_lt_top
/--
info: 'VacuumTransport.monotone_exhaust' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.monotone_exhaust
/--
info: 'VacuumTransport.exists_mem_exhaust' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_mem_exhaust
/--
info: 'VacuumTransport.eLpNorm_top_le_of_forall_simpleFunc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_top_le_of_forall_simpleFunc
/--
info: 'VacuumTransport.lintegral_indicator_rpow_le_of_forall_simpleFunc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_indicator_rpow_le_of_forall_simpleFunc
/--
info: 'VacuumTransport.eLpNorm_le_of_forall_simpleFunc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_le_of_forall_simpleFunc
/--
info: 'VacuumTransport.cpowPhase_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cpowPhase_zero
/--
info: 'VacuumTransport.cpowPhase_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cpowPhase_of_ne
/--
info: 'VacuumTransport.norm_phase_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_phase_of_ne
/--
info: 'VacuumTransport.cpowPhase_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cpowPhase_one
/--
info: 'VacuumTransport.norm_cpowPhase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_cpowPhase
/--
info: 'VacuumTransport.norm_cpowPhase_le_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_cpowPhase_le_rpow
/--
info: 'VacuumTransport.norm_cpowPhase_le_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_cpowPhase_le_max
/--
info: 'VacuumTransport.differentiable_cpowPhase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.differentiable_cpowPhase
/--
info: 'VacuumTransport.indSF_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.indSF_apply
/--
info: 'VacuumTransport.simpleFunc_sum_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.simpleFunc_sum_apply
/--
info: 'VacuumTransport.map_eq_sum_indSF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.map_eq_sum_indSF
/--
info: 'VacuumTransport.IsAELinear.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsAELinear.zero
/--
info: 'VacuumTransport.IsAELinear.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsAELinear.sum
/--
info: 'VacuumTransport.enorm_integral_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_integral_mul_le
/--
info: 'VacuumTransport.integral_map_mul_map_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integral_map_mul_map_eq_sum
/--
info: 'VacuumTransport.eLpNorm_map_cpowPhase_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_map_cpowPhase_le_one
/--
info: 'VacuumTransport.holderConjugate_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.holderConjugate_ofReal
/--
info: 'VacuumTransport.integrable_map_of_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_map_of_integrable
/--
info: 'VacuumTransport.coe_indSF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.coe_indSF
/--
info: 'VacuumTransport.integrable_indSF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_indSF
/--
info: 'VacuumTransport.eLpNorm_indSF_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_indSF_lt_top
/--
info: 'VacuumTransport.differentiable_expFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.differentiable_expFamily
/--
info: 'VacuumTransport.re_expFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.re_expFamily
/--
info: 'VacuumTransport.expFamily_theta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.expFamily_theta
/--
info: 'VacuumTransport.map_cpowPhase_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.map_cpowPhase_one
/--
info: 'VacuumTransport.riesz_thorin_bilinear_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.riesz_thorin_bilinear_core
/--
info: 'VacuumTransport.eLpNorm_simpleFunc_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_simpleFunc_lt_top
/--
info: 'VacuumTransport.enorm_ofReal_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_ofReal_complex
/--
info: 'VacuumTransport.riesz_thorin_bilinear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.riesz_thorin_bilinear
/--
info: 'VacuumTransport.inv_eq_ofReal_toReal_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.inv_eq_ofReal_toReal_inv
/--
info: 'VacuumTransport.eq_inv_ofReal_toReal_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eq_inv_ofReal_toReal_inv
/--
info: 'VacuumTransport.toReal_inv_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.toReal_inv_mem_Icc
/--
info: 'VacuumTransport.riesz_thorin_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.riesz_thorin_interpolation
/--
info: 'VacuumTransport.riesz_thorin_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.riesz_thorin_of_tendsto
/--
info: 'VacuumTransport.tendsto_eLpNorm_zero_of_dominated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_eLpNorm_zero_of_dominated
/--
info: 'VacuumTransport.capTheta_spec_of_three_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capTheta_spec_of_three_le
/--
info: 'VacuumTransport.lintegral_rpow_lt_top_of_memLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_rpow_lt_top_of_memLp
/--
info: 'VacuumTransport.M13_eLpNorm_le_rieszThorin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M13_eLpNorm_le_rieszThorin
/--
info: 'VacuumTransport.M13_capSum_le_rieszThorin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M13_capSum_le_rieszThorin
/-! ### `VacuumTransport/HarmonicAnalysis/SquareVecComplete.lean` -/

/--
info: 'VacuumTransport.IsCS.toS_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsCS.toS_apply
/--
info: 'VacuumTransport.IsCS.coe_toS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsCS.coe_toS
/--
info: 'VacuumTransport.IsCS.dil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsCS.dil
/--
info: 'VacuumTransport.IsCS.const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsCS.const_mul
/--
info: 'VacuumTransport.IsCS.mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsCS.mul_left
/--
info: 'VacuumTransport.IsCS.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsCS.add
/--
info: 'VacuumTransport.IsCS.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsCS.sub
/--
info: 'VacuumTransport.IsCS.mul_of_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsCS.mul_of_vanish
/--
info: 'VacuumTransport.IsCS.exists_support_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsCS.exists_support_subset
/--
info: 'VacuumTransport.smult_eq_kconv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smult_eq_kconv
/--
info: 'VacuumTransport.fourier_smult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_smult
/--
info: 'VacuumTransport.schwartz_eq_of_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.schwartz_eq_of_fourier
/--
info: 'VacuumTransport.fourier_coe_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_coe_sum
/--
info: 'VacuumTransport.fourier_coe_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_coe_sub
/--
info: 'VacuumTransport.fourier_coe_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_coe_add
/--
info: 'VacuumTransport.smult_smult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smult_smult
/--
info: 'VacuumTransport.smult_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smult_congr
/--
info: 'VacuumTransport.smult_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smult_eq_self
/--
info: 'VacuumTransport.smult_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smult_eq_zero
/--
info: 'VacuumTransport.smult_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smult_sum
/--
info: 'VacuumTransport.smult_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smult_sub
/--
info: 'VacuumTransport.smult_eq_symbolOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smult_eq_symbolOp
/--
info: 'VacuumTransport.enorm_kconv_le_convMaj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_kconv_le_convMaj
/--
info: 'VacuumTransport.phiRad_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.phiRad_norm
/--
info: 'VacuumTransport.phiRad_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.phiRad_nonneg
/--
info: 'VacuumTransport.antitoneOn_phiRad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.antitoneOn_phiRad
/--
info: 'VacuumTransport.measurable_phiRad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_phiRad
/--
info: 'VacuumTransport.lintegral_phiRad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_phiRad
/--
info: 'VacuumTransport.enorm_smult_dil_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_smult_dil_le
/--
info: 'VacuumTransport.fourier_mul_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_mul_schwartz
/--
info: 'VacuumTransport.exists_of_fourier_mul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_of_fourier_mul_ne_zero
/--
info: 'VacuumTransport.FAnn.mul_FBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn.mul_FBall
/--
info: 'VacuumTransport.FBall.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FBall.mul
/--
info: 'VacuumTransport.FAnn.smult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn.smult
/--
info: 'VacuumTransport.FBall.smult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FBall.smult
/--
info: 'VacuumTransport.fourier_ne_zero_of_smult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_ne_zero_of_smult
/--
info: 'VacuumTransport.rpow_finset_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rpow_finset_sum_le
/--
info: 'VacuumTransport.convMaj_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.convMaj_rpow_le
/--
info: 'VacuumTransport.lintegral_convMaj_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_convMaj_rpow_le
/--
info: 'VacuumTransport.hlMaximalConst_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximalConst_ne_zero
/--
info: 'VacuumTransport.hlMaximalConst_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hlMaximalConst_ne_top
/--
info: 'VacuumTransport.lintegral_sqFun_radial_le_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_sqFun_radial_le_low
/--
info: 'VacuumTransport.vecConst_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vecConst_ne_top
/--
info: 'VacuumTransport.vector_convolution_all_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vector_convolution_all_s
/--
info: 'VacuumTransport.nontrivial_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.nontrivial_euclidean
/--
info: 'VacuumTransport.isCS_lpPsiC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isCS_lpPsiC
/--
info: 'VacuumTransport.isCS_bumpC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isCS_bumpC
/--
info: 'VacuumTransport.bumpC_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bumpC_eq_one
/--
info: 'VacuumTransport.bumpC_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bumpC_eq_zero
/--
info: 'VacuumTransport.fourier_Pj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_Pj
/--
info: 'VacuumTransport.fourier_Sj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_Sj
/--
info: 'VacuumTransport.lpDelta_eq_Pj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpDelta_eq_Pj
/--
info: 'VacuumTransport.sum_Icc_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_Icc_telescope
/--
info: 'VacuumTransport.sum_Icc_telescope'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_Icc_telescope'
/--
info: 'VacuumTransport.lpPsiC_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpPsiC_dyadic
/--
info: 'VacuumTransport.sum_lpPsiC_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_lpPsiC_Icc
/--
info: 'VacuumTransport.sum_Pj_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_Pj_eq
/--
info: 'VacuumTransport.smult_dil_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smult_dil_eq_sum
/--
info: 'VacuumTransport.enorm_kconv_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_kconv_shift_le
/--
info: 'VacuumTransport.phiMaj_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.phiMaj_shift_le
/--
info: 'VacuumTransport.enorm_smult_dil_shift_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_smult_dil_shift_le
/--
info: 'VacuumTransport.vec_phiRad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vec_phiRad
/--
info: 'VacuumTransport.rpow_sum_le_card_rpow_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rpow_sum_le_card_rpow_mul
/--
info: 'VacuumTransport.sqConst_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sqConst_ne_top
/--
info: 'VacuumTransport.sq_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sq_finset
/--
info: 'VacuumTransport.translated_square_function_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.translated_square_function_Lp
/--
info: 'VacuumTransport.eLpNorm_le_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_le_of_pairing
/--
info: 'VacuumTransport.integral_mul_smult_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integral_mul_smult_eq
/--
info: 'VacuumTransport.isCS_dtilC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isCS_dtilC
/--
info: 'VacuumTransport.dtilC_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dtilC_eq_one
/--
info: 'VacuumTransport.dtilC_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dtilC_support
/--
info: 'VacuumTransport.dtilC_dil_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dtilC_dil_eq_one
/--
info: 'VacuumTransport.converse_square_function_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.converse_square_function_Lp
/--
info: 'VacuumTransport.exists_bound_a₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_bound_a₁
/--
info: 'VacuumTransport.measurable_a₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_a₁
/--
info: 'VacuumTransport.contDiffOn_Ia₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_Ia₁
/--
info: 'VacuumTransport.integrable_opA_symbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_opA_symbol
/--
info: 'VacuumTransport.integrable_exp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_exp_smul
/--
info: 'VacuumTransport.opA_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.opA_sum
/--
info: 'VacuumTransport.opA_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.opA_sub
/--
info: 'VacuumTransport.opA_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.opA_add
/--
info: 'VacuumTransport.IsCS.mulA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsCS.mulA
/--
info: 'VacuumTransport.opA_smult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.opA_smult
/--
info: 'VacuumTransport.opA_eq_smult_of_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.opA_eq_smult_of_eq_one
/--
info: 'VacuumTransport.convMaj_phiRad_le_maximal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.convMaj_phiRad_le_maximal
/--
info: 'VacuumTransport.opA_dyadic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.opA_dyadic_bound
/--
info: 'VacuumTransport.sum_zpow_Icc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_zpow_Icc_le
/--
info: 'VacuumTransport.maj4_lowpass_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.maj4_lowpass_bound
/-! ### `VacuumTransport/LocalizationAndCutoffs.lean` -/

/--
info: 'VacuumTransport.rpow_third_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rpow_third_cube
/--
info: 'VacuumTransport.kappa_add_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kappa_add_pos
/--
info: 'VacuumTransport.cubeRootCutoff_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubeRootCutoff_contDiff
/--
info: 'VacuumTransport.cubeRootConst_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubeRootConst_contDiff
/--
info: 'VacuumTransport.cubeRootCutoff_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubeRootCutoff_hasCompactSupport
/--
info: 'VacuumTransport.cubeRootConst_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubeRootConst_hasCompactSupport
/--
info: 'VacuumTransport.cube_sub_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cube_sub_cube
/--
info: 'VacuumTransport.lem_M11_cube_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lem_M11_cube_root
/--
info: 'VacuumTransport.cubeSum_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubeSum_contDiff
/--
info: 'VacuumTransport.cubicBump_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubicBump_contDiffOn
/--
info: 'VacuumTransport.cubicBump_sum_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubicBump_sum_cube
/--
info: 'VacuumTransport.cubicBump_mul_sum_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubicBump_mul_sum_cube
/--
info: 'VacuumTransport.cubic_partition_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubic_partition_on
/--
info: 'VacuumTransport.stdBump_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.stdBump_contDiff
/--
info: 'VacuumTransport.exists_cube_root_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_cube_root_witness
/--
info: 'VacuumTransport.exists_cubic_partition_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_cubic_partition_witness
/--
info: 'VacuumTransport.eventually_abs_le_of_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eventually_abs_le_of_tendsto_zero
/--
info: 'VacuumTransport.FlatBandInputs.perturb_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FlatBandInputs.perturb_I
/--
info: 'VacuumTransport.FlatBandInputs.ofTendstoZero_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FlatBandInputs.ofTendstoZero_I
/--
info: 'VacuumTransport.ShrinkingBallData.p_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.p_pos
/--
info: 'VacuumTransport.ShrinkingBallData.C₁_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.C₁_nonneg
/--
info: 'VacuumTransport.ShrinkingBallData.C₃_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.C₃_nonneg
/--
info: 'VacuumTransport.ShrinkingBallData.good_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.good_subset
/--
info: 'VacuumTransport.ShrinkingBallData.bad_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.bad_subset
/--
info: 'VacuumTransport.ShrinkingBallData.mem_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.mem_good
/--
info: 'VacuumTransport.ShrinkingBallData.mem_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.mem_bad
/--
info: 'VacuumTransport.ShrinkingBallData.bad_ball_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.bad_ball_bound
/--
info: 'VacuumTransport.ShrinkingBallData.good_ball_freeze_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.good_ball_freeze_bound
/--
info: 'VacuumTransport.ShrinkingBallData.quant_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.quant_split
/--
info: 'VacuumTransport.ShrinkingBallData.GBsum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.GBsum_eq_zero
/--
info: 'VacuumTransport.ShrinkingBallData.GBsum_abs_le_worst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.GBsum_abs_le_worst
/--
info: 'VacuumTransport.ShrinkingBallData.GB_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.GB_of_le
/--
info: 'VacuumTransport.ShrinkingBallData.ball_split_limsup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.ball_split_limsup
/--
info: 'VacuumTransport.ShrinkingBallData.good_ball_flat_of_extraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.good_ball_flat_of_extraction
/--
info: 'VacuumTransport.ShrinkingBallData.shrinkingBall_cubic_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ShrinkingBallData.shrinkingBall_cubic_tendsto_zero
/--
info: 'VacuumTransport.exists_shrinkingBall_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_shrinkingBall_witness
/-! ### `VacuumTransport/LpAndDiagonalCollar/DiagonalCollar.lean` -/

/--
info: 'VacuumTransport.euler_homogeneous_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.euler_homogeneous_ray
/--
info: 'VacuumTransport.sigma_diag_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sigma_diag_eq_zero
/--
info: 'VacuumTransport.sigma_antidiag_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sigma_antidiag_eq_zero
/--
info: 'VacuumTransport.sigma_eq_taylor_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sigma_eq_taylor_remainder
/--
info: 'VacuumTransport.sigma_collar_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sigma_collar_quadratic
/--
info: 'VacuumTransport.sigma_collar_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sigma_collar_le
/--
info: 'VacuumTransport.sepWeight_diag_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sepWeight_diag_eq_zero
/--
info: 'VacuumTransport.sepWeight_antidiag_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sepWeight_antidiag_eq_zero
/--
info: 'VacuumTransport.card_le_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.card_le_of_separated
/--
info: 'VacuumTransport.collar_partner_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.collar_partner_count
/--
info: 'VacuumTransport.collar_partner_count_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.collar_partner_count_euclidean
/--
info: 'VacuumTransport.mul3_le_cube_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mul3_le_cube_avg
/--
info: 'VacuumTransport.sum_pairs_fst_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_pairs_fst_le
/--
info: 'VacuumTransport.sum_pairs_snd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_pairs_snd_le
/--
info: 'VacuumTransport.DiagonalCollarInputs.diag_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.DiagonalCollarInputs.diag_bound
/--
info: 'VacuumTransport.flat_cubic_tendsto_zero_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.flat_cubic_tendsto_zero_of_collar
/--
info: 'VacuumTransport.exists_euler_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_euler_witness
/--
info: 'VacuumTransport.exists_separated_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_separated_witness
/--
info: 'VacuumTransport.exists_DiagonalCollarInputs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_DiagonalCollarInputs_witness
/--
info: 'VacuumTransport.exists_flat_collar_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_flat_collar_witness
/-! ### `VacuumTransport/LpAndDiagonalCollar/FourierPDE.lean` -/

/--
info: 'VacuumTransport.SchwartzPDE.inner_eb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.inner_eb
/--
info: 'VacuumTransport.SchwartzPDE.covOf_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.covOf_apply
/--
info: 'VacuumTransport.SchwartzPDE.tg_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.tg_coord
/--
info: 'VacuumTransport.SchwartzPDE.lineDeriv_eb_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.lineDeriv_eb_eq
/--
info: 'VacuumTransport.SchwartzPDE.PopL_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.PopL_diag
/--
info: 'VacuumTransport.SchwartzPDE.isBilin_PopL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.isBilin_PopL
/--
info: 'VacuumTransport.SchwartzPDE.Pop_g_single_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.Pop_g_single_eq_sum
/--
info: 'VacuumTransport.SchwartzPDE.Pop_g_eq_sum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.Pop_g_eq_sum_single
/--
info: 'VacuumTransport.SchwartzPDE.FM_smul_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.FM_smul_apply
/--
info: 'VacuumTransport.SchwartzPDE.FM_comp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.FM_comp_apply
/--
info: 'VacuumTransport.SchwartzPDE.FM_sum_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.FM_sum_apply
/--
info: 'VacuumTransport.SchwartzPDE.FM_add_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.FM_add_apply
/--
info: 'VacuumTransport.SchwartzPDE.FM_zero_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.FM_zero_apply
/--
info: 'VacuumTransport.SchwartzPDE.d2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.d2_eq
/--
info: 'VacuumTransport.SchwartzPDE.Pmult_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.Pmult_eq
/--
info: 'VacuumTransport.SchwartzPDE.Pmult_tg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.Pmult_tg
/--
info: 'VacuumTransport.SchwartzPDE.Dmult_tg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.Dmult_tg
/--
info: 'VacuumTransport.SchwartzPDE.lineDeriv_eb_eq'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.lineDeriv_eb_eq'
/--
info: 'VacuumTransport.SchwartzPDE.PbD_eq_sum_Pmult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.PbD_eq_sum_Pmult
/--
info: 'VacuumTransport.SchwartzPDE.PbD_eq_fourierMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.PbD_eq_fourierMultiplier
/--
info: 'VacuumTransport.SchwartzPDE.gauge_basis_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.gauge_basis_sum
/--
info: 'VacuumTransport.SchwartzPDE.gauge_multiplier_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.gauge_multiplier_zero
/--
info: 'VacuumTransport.SchwartzPDE.PbD_symGrad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.PbD_symGrad
/--
info: 'VacuumTransport.SchwartzPDE.exists_schwartz_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.exists_schwartz_ne_zero
/--
info: 'VacuumTransport.SchwartzPDE.PbD_symbol_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.PbD_symbol_ne_zero
/--
info: 'VacuumTransport.SchwartzPDE.exists_gauge_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SchwartzPDE.exists_gauge_witness
/-! ### `VacuumTransport/LpAndDiagonalCollar/LpEstimates.lean` -/

/--
info: 'VacuumTransport.eLpNorm_le_interpolate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_le_interpolate
/--
info: 'VacuumTransport.ennreal_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ennreal_three_eq
/--
info: 'VacuumTransport.M12_X1_interp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M12_X1_interp
/--
info: 'VacuumTransport.M12_X1_large' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M12_X1_large
/--
info: 'VacuumTransport.M12_eLpNorm_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M12_eLpNorm_tendsto_zero
/--
info: 'VacuumTransport.eLpNorm_count_prod_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_count_prod_rpow
/--
info: 'VacuumTransport.M13_capSum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M13_capSum_le
/--
info: 'VacuumTransport.norm_integral_le_holder3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_integral_le_holder3
/--
info: 'VacuumTransport.ofReal_inv_sum_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ofReal_inv_sum_three
/--
info: 'VacuumTransport.M19_forcing_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M19_forcing_exponents
/--
info: 'VacuumTransport.M19_freeze_exponents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M19_freeze_exponents
/--
info: 'VacuumTransport.M19_holderTriple_t' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M19_holderTriple_t
/--
info: 'VacuumTransport.M19_holderConjugate_t' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M19_holderConjugate_t
/--
info: 'VacuumTransport.M19_forcing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M19_forcing_bound
/--
info: 'VacuumTransport.M19_commutator_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M19_commutator_bound
/--
info: 'VacuumTransport.skew_freezing_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.skew_freezing_cancel
/--
info: 'VacuumTransport.memLp_of_le_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.memLp_of_le_ofReal
/--
info: 'VacuumTransport.toReal_mul3_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.toReal_mul3_le
/--
info: 'VacuumTransport.M19_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M19_tendsto_zero
/--
info: 'VacuumTransport.eLpNorm_const_dirac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_const_dirac
/--
info: 'VacuumTransport.enorm_inv_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_inv_succ
/--
info: 'VacuumTransport.exists_M12_eLpNorm_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_M12_eLpNorm_witness
/--
info: 'VacuumTransport.exists_M13_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_M13_witness
/--
info: 'VacuumTransport.exists_M19_forcing_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_M19_forcing_witness
/--
info: 'VacuumTransport.exists_skew_freezing_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_skew_freezing_witness
/--
info: 'VacuumTransport.exists_MixedTestInputs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_MixedTestInputs_witness
/-! ### `VacuumTransport/Microlocal/Commutator.lean` -/

/--
info: 'VacuumTransport.Microlocal.norm_sq_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_sq_eq_integral
/--
info: 'VacuumTransport.Microlocal.norm_FTL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_FTL
/--
info: 'VacuumTransport.Microlocal.norm_FTiL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_FTiL
/--
info: 'VacuumTransport.Microlocal.opNorm_le_of_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.opNorm_le_of_inner_le
/--
info: 'VacuumTransport.Microlocal.bdd_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bdd_ofReal
/--
info: 'VacuumTransport.Microlocal.mulOp_toLp_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mulOp_toLp_schwartz
/--
info: 'VacuumTransport.Microlocal.memLp_kap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.memLp_kap
/--
info: 'VacuumTransport.Microlocal.norm_kap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_kap_le
/--
info: 'VacuumTransport.Microlocal.fmult_schwartz_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fmult_schwartz_ae
/--
info: 'VacuumTransport.Microlocal.tendsto_mulOp_fmult_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_mulOp_fmult_schwartz
/--
info: 'VacuumTransport.Microlocal.isCC_mulOp_fmult_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isCC_mulOp_fmult_schwartz
/--
info: 'VacuumTransport.Microlocal.memLp_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.memLp_conj
/--
info: 'VacuumTransport.Microlocal.isCC_fmult_mulOp_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isCC_fmult_mulOp_schwartz
/--
info: 'VacuumTransport.Microlocal.mem_tailSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mem_tailSet
/--
info: 'VacuumTransport.Microlocal.measurableSet_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.measurableSet_tail
/--
info: 'VacuumTransport.Microlocal.integrable_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integrable_tail
/--
info: 'VacuumTransport.Microlocal.tailMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tailMass_nonneg
/--
info: 'VacuumTransport.Microlocal.tendsto_tailMass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_tailMass
/--
info: 'VacuumTransport.Microlocal.norm_highPass_commutator_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_highPass_commutator_le
/--
info: 'VacuumTransport.Microlocal.lowPass_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.lowPass_apply
/--
info: 'VacuumTransport.Microlocal.lowPass_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.lowPass_conj
/--
info: 'VacuumTransport.Microlocal.bump_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bump_eq_one
/--
info: 'VacuumTransport.Microlocal.isCC_commutator_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isCC_commutator_schwartz
/--
info: 'VacuumTransport.Microlocal.isCC_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isCC_commutator
/--
info: 'VacuumTransport.Microlocal.exists_schwartz_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_schwartz_near
/--
info: 'VacuumTransport.Microlocal.isCC_commutator_of_compactSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isCC_commutator_of_compactSupport
/--
info: 'VacuumTransport.Microlocal.bdd_of_compactSupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bdd_of_compactSupport
/--
info: 'VacuumTransport.Microlocal.memLp_two_of_compactSupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.memLp_two_of_compactSupport
/--
info: 'VacuumTransport.Microlocal.isCC_mulOp_fmult_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isCC_mulOp_fmult_of_tendsto
/-! ### `VacuumTransport/Microlocal/DefectMeasure.lean` -/

/--
info: 'VacuumTransport.Microlocal.qf_congr_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_congr_sphere
/--
info: 'VacuumTransport.Microlocal.qf_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_add_left
/--
info: 'VacuumTransport.Microlocal.qf_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_smul_left
/--
info: 'VacuumTransport.Microlocal.qf_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_sub_left
/--
info: 'VacuumTransport.Microlocal.qf_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_sum_left
/--
info: 'VacuumTransport.Microlocal.qf_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_add_right
/--
info: 'VacuumTransport.Microlocal.qf_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_sub_right
/--
info: 'VacuumTransport.Microlocal.qf_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_smul_right
/--
info: 'VacuumTransport.Microlocal.qf_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_sum_right
/--
info: 'VacuumTransport.Microlocal.qf_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_zero_right
/--
info: 'VacuumTransport.Microlocal.norm_qf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_qf_le
/--
info: 'VacuumTransport.Microlocal.norm_qf_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_qf_sub_le
/--
info: 'VacuumTransport.Microlocal.δn_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.δn_pos
/--
info: 'VacuumTransport.Microlocal.tendsto_δn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_δn
/--
info: 'VacuumTransport.Microlocal.continuous_tc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_tc
/--
info: 'VacuumTransport.Microlocal.norm_tc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_tc_le
/--
info: 'VacuumTransport.Microlocal.bdd_tc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bdd_tc
/--
info: 'VacuumTransport.Microlocal.qf_interp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_interp
/--
info: 'VacuumTransport.Microlocal.exists_tentConvergent_subseq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_tentConvergent_subseq
/--
info: 'VacuumTransport.Microlocal.cauchySeq_of_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.cauchySeq_of_approx
/--
info: 'VacuumTransport.Microlocal.exists_interp_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_interp_approx
/--
info: 'VacuumTransport.Microlocal.exists_interpS_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_interpS_approx
/--
info: 'VacuumTransport.Microlocal.homExt_ofReal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_ofReal_eq
/--
info: 'VacuumTransport.Microlocal.adjoint_fmult_homExt_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.adjoint_fmult_homExt_real
/--
info: 'VacuumTransport.Microlocal.TentConvergent.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.bound
/--
info: 'VacuumTransport.Microlocal.TentConvergent.tendsto_Lf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.tendsto_Lf
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lf_congr_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lf_congr_sphere
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lf_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lf_add_left
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lf_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lf_smul_left
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lf_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lf_sub_left
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lf_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lf_add_right
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lf_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lf_sub_right
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lf_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lf_smul_right
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lf_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lf_sum_right
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lf_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lf_zero_right
/--
info: 'VacuumTransport.Microlocal.TentConvergent.norm_Lf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.norm_Lf_le
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lf_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lf_nonneg
/--
info: 'VacuumTransport.Microlocal.TentConvergent.im_Lf_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.im_Lf_eq_zero
/-! ### `VacuumTransport/Microlocal/GaugeFreeStress.lean` -/

/--
info: 'VacuumTransport.Microlocal.compl_inter_ball_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.compl_inter_ball_nonempty
/--
info: 'VacuumTransport.Microlocal.continuous_openApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_openApprox
/--
info: 'VacuumTransport.Microlocal.openApprox_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.openApprox_nonneg
/--
info: 'VacuumTransport.Microlocal.openApprox_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.openApprox_le_one
/--
info: 'VacuumTransport.Microlocal.openApprox_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.openApprox_eq_zero
/--
info: 'VacuumTransport.Microlocal.hasCompactSupport_openApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hasCompactSupport_openApprox
/--
info: 'VacuumTransport.Microlocal.monotone_openApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.monotone_openApprox
/--
info: 'VacuumTransport.Microlocal.tendsto_openApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_openApprox
/--
info: 'VacuumTransport.Microlocal.iSup_ofReal_openApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.iSup_ofReal_openApprox
/--
info: 'VacuumTransport.Microlocal.isCountablySpanning_isOpen'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isCountablySpanning_isOpen'
/--
info: 'VacuumTransport.Microlocal.measurableSpace_Xs_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.measurableSpace_Xs_eq
/--
info: 'VacuumTransport.Microlocal.isBoxTest_openApprox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isBoxTest_openApprox
/--
info: 'VacuumTransport.Microlocal.measurable_boxTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.measurable_boxTest
/--
info: 'VacuumTransport.Microlocal.boxTest_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.boxTest_nonneg
/--
info: 'VacuumTransport.Microlocal.boxTest_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.boxTest_le_one
/--
info: 'VacuumTransport.Microlocal.integrable_boxTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integrable_boxTest
/--
info: 'VacuumTransport.Microlocal.lintegral_boxTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.lintegral_boxTest
/--
info: 'VacuumTransport.Microlocal.measure_box_eq_iSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.measure_box_eq_iSup
/--
info: 'VacuumTransport.Microlocal.measure_eq_of_boxTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.measure_eq_of_boxTest
/--
info: 'VacuumTransport.Microlocal.ae_eq_zero_of_boxTest_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ae_eq_zero_of_boxTest_real
/--
info: 'VacuumTransport.Microlocal.ae_eq_zero_of_boxTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ae_eq_zero_of_boxTest
/--
info: 'VacuumTransport.Microlocal.qf_add_add_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_add_add_sub
/--
info: 'VacuumTransport.Microlocal.qf_smul'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_smul'
/--
info: 'VacuumTransport.Microlocal.qf_sum_smul_fintype' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_sum_smul_fintype
/--
info: 'VacuumTransport.Microlocal.integral_ofReal_boxTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integral_ofReal_boxTest
/--
info: 'VacuumTransport.Microlocal.continuous_ofReal_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_ofReal_of
/--
info: 'VacuumTransport.Microlocal.hasCompactSupport_ofReal_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hasCompactSupport_ofReal_of
/--
info: 'VacuumTransport.Microlocal.sum_single_smul_eq_fintype' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_single_smul_eq_fintype
/--
info: 'VacuumTransport.Microlocal.sum_comb_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_comb_add
/--
info: 'VacuumTransport.Microlocal.sum_comb_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_comb_sub
/--
info: 'VacuumTransport.Microlocal.sum_comb_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_comb_smul
/--
info: 'VacuumTransport.Microlocal.isHermitian_of_im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isHermitian_of_im_eq_zero
/--
info: 'VacuumTransport.Microlocal.exists_bound_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_bound_prod
/--
info: 'VacuumTransport.Microlocal.denseRange_ratVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.denseRange_ratVec
/--
info: 'VacuumTransport.Microlocal.exists_quadFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_quadFamily
/--
info: 'VacuumTransport.Microlocal.QuadFamily.limR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.limR
/--
info: 'VacuumTransport.Microlocal.QuadFamily.parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.parallelogram
/--
info: 'VacuumTransport.Microlocal.QuadFamily.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.smul
/--
info: 'VacuumTransport.Microlocal.QuadFamily.τ_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.τ_apply
/--
info: 'VacuumTransport.Microlocal.QuadFamily.add_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.add_apply_le
/--
info: 'VacuumTransport.Microlocal.QuadFamily.absolutelyContinuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.absolutelyContinuous
/--
info: 'VacuumTransport.Microlocal.QuadFamily.measurable_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.measurable_r
/--
info: 'VacuumTransport.Microlocal.QuadFamily.integrable_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.integrable_r
/--
info: 'VacuumTransport.Microlocal.QuadFamily.r_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.r_nonneg
/--
info: 'VacuumTransport.Microlocal.QuadFamily.measurable_rC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.measurable_rC
/--
info: 'VacuumTransport.Microlocal.QuadFamily.integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.integral_eq
/--
info: 'VacuumTransport.Microlocal.QuadFamily.integrable_r_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.integrable_r_mul
/--
info: 'VacuumTransport.Microlocal.QuadFamily.measurable_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.measurable_D
/--
info: 'VacuumTransport.Microlocal.QuadFamily.integrable_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.integrable_D
/--
info: 'VacuumTransport.Microlocal.QuadFamily.tendsto_qf_pm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.tendsto_qf_pm
/--
info: 'VacuumTransport.Microlocal.QuadFamily.tendsto_qf_mp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.tendsto_qf_mp
/--
info: 'VacuumTransport.Microlocal.QuadFamily.integral_D_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.integral_D_eq
/--
info: 'VacuumTransport.Microlocal.QuadFamily.tendsto_sf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.tendsto_sf
/--
info: 'VacuumTransport.Microlocal.QuadFamily.quad_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.quad_eq_sum
/--
info: 'VacuumTransport.Microlocal.QuadFamily.measurable_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.measurable_quad
/--
info: 'VacuumTransport.Microlocal.QuadFamily.integrable_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.integrable_quad
/--
info: 'VacuumTransport.Microlocal.QuadFamily.ae_quad_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.ae_quad_eq
/--
info: 'VacuumTransport.Microlocal.QuadFamily.psd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.QuadFamily.psd
/--
info: 'VacuumTransport.Microlocal.exists_matrixDefect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_matrixDefect
/--
info: 'VacuumTransport.Microlocal.trace_mul_eq_sum_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_mul_eq_sum_eigen
/--
info: 'VacuumTransport.Microlocal.trace_mul_eq_zero_of_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_mul_eq_zero_of_range
/--
info: 'VacuumTransport.Microlocal.trace_mul_nonneg_of_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_mul_nonneg_of_range
/--
info: 'VacuumTransport.Microlocal.isCC_fmult_mulOp_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isCC_fmult_mulOp_comm
/--
info: 'VacuumTransport.Microlocal.tendsto_sf_fmult_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_sf_fmult_sub
/--
info: 'VacuumTransport.Microlocal.MatrixDefect.tendsto_sf_fmult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.MatrixDefect.tendsto_sf_fmult
/--
info: 'VacuumTransport.Microlocal.dS_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dS_apply
/--
info: 'VacuumTransport.Microlocal.fourier_dS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fourier_dS
/--
info: 'VacuumTransport.Microlocal.bdd_homExt_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bdd_homExt_coord
/--
info: 'VacuumTransport.Microlocal.continuous_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_coord
/--
info: 'VacuumTransport.Microlocal.fmult_dS_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fmult_dS_symm
/--
info: 'VacuumTransport.Microlocal.continuous_rzS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_rzS
/--
info: 'VacuumTransport.Microlocal.homExt_sum_sq_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_sum_sq_ae
/--
info: 'VacuumTransport.Microlocal.sum_fmult_coord_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_fmult_coord_sq
/--
info: 'VacuumTransport.Microlocal.dS_eq_rz_lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dS_eq_rz_lam
/--
info: 'VacuumTransport.Microlocal.WeaklyNull.finsetSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.WeaklyNull.finsetSum
/--
info: 'VacuumTransport.Microlocal.weaklyNull_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.weaklyNull_of_dense
/--
info: 'VacuumTransport.Microlocal.inner_toLp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_toLp_eq
/--
info: 'VacuumTransport.Microlocal.conjMul_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.conjMul_apply
/--
info: 'VacuumTransport.Microlocal.inner_toLp_dS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_toLp_dS
/--
info: 'VacuumTransport.Microlocal.dense_range_schwartz_toLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dense_range_schwartz_toLp
/--
info: 'VacuumTransport.Microlocal.weaklyNull_dS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.weaklyNull_dS
/--
info: 'VacuumTransport.Microlocal.weaklyNull_lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.weaklyNull_lam
/--
info: 'VacuumTransport.Microlocal.exists_smooth_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_smooth_approx
/--
info: 'VacuumTransport.Microlocal.ae_eq_zero_of_smoothTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ae_eq_zero_of_smoothTest
/--
info: 'VacuumTransport.Microlocal.IsBilinArr.expand_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsBilinArr.expand_left
/--
info: 'VacuumTransport.Microlocal.IsBilinArr.expand_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsBilinArr.expand_right
/--
info: 'VacuumTransport.Microlocal.IsBilinArr.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsBilinArr.expand
/--
info: 'VacuumTransport.Microlocal.IsBilinArr.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsBilinArr.sub
/--
info: 'VacuumTransport.Microlocal.IsBilinArr.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsBilinArr.add
/--
info: 'VacuumTransport.Microlocal.IsBilinArr.const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsBilinArr.const_mul
/--
info: 'VacuumTransport.Microlocal.IsBilinArr.finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsBilinArr.finset_sum
/--
info: 'VacuumTransport.Microlocal.IsSymVec.re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsSymVec.re
/--
info: 'VacuumTransport.Microlocal.IsSymVec.im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsSymVec.im
/--
info: 'VacuumTransport.Microlocal.IsBilinArr.star_coefMat_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsBilinArr.star_coefMat_mulVec
/--
info: 'VacuumTransport.Microlocal.isBilinArr_Pform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isBilinArr_Pform
/--
info: 'VacuumTransport.Microlocal.isBilinArr_dP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isBilinArr_dP
/--
info: 'VacuumTransport.Microlocal.isBilinArr_dMetricP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isBilinArr_dMetricP
/--
info: 'VacuumTransport.Microlocal.Vg_g_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Vg_g_add
/--
info: 'VacuumTransport.Microlocal.Vg_g_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Vg_g_smul
/--
info: 'VacuumTransport.Microlocal.Ucirc_g_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Ucirc_g_add
/--
info: 'VacuumTransport.Microlocal.Ucirc_g_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Ucirc_g_smul
/--
info: 'VacuumTransport.Microlocal.isBilinArr_screen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isBilinArr_screen
/--
info: 'VacuumTransport.Microlocal.Pop_g_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Pop_g_isSymm
/--
info: 'VacuumTransport.Microlocal.eq_zero_of_frob_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.eq_zero_of_frob_self
/--
info: 'VacuumTransport.Microlocal.Pop_g_eq_zero_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Pop_g_eq_zero_of_forall
/--
info: 'VacuumTransport.Microlocal.Pop_g_eq_zero_of_coefMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Pop_g_eq_zero_of_coefMat
/--
info: 'VacuumTransport.Microlocal.trace_coefMat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_coefMat_eq
/--
info: 'VacuumTransport.Microlocal.dP_g_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dP_g_gauge
/--
info: 'VacuumTransport.Microlocal.dMetricP_g_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dMetricP_g_gauge
/--
info: 'VacuumTransport.Microlocal.trace_dMetricP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_dMetricP
/--
info: 'VacuumTransport.Microlocal.trace_dP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_dP
/--
info: 'VacuumTransport.Microlocal.screen_trace_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.screen_trace_nonneg
/--
info: 'VacuumTransport.Microlocal.hasCompactSupport_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hasCompactSupport_fst
/--
info: 'VacuumTransport.Microlocal.ae_eq_zero_of_smoothTest_loc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ae_eq_zero_of_smoothTest_loc
/--
info: 'VacuumTransport.Microlocal.sum_sq_cv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_sq_cv
/--
info: 'VacuumTransport.Microlocal.cv_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.cv_ne_zero
/--
info: 'VacuumTransport.Microlocal.bdot_g_mat_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bdot_g_mat_mulVec
/--
info: 'VacuumTransport.Microlocal.Pform_g_Eu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Pform_g_Eu
/--
info: 'VacuumTransport.Microlocal.dMetricP_g_Eu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dMetricP_g_Eu
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.weaklyNull_w' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.weaklyNull_w
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.continuous_coefB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.continuous_coefB
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.continuous_dBformI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.continuous_dBformI
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.continuous_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.continuous_coord
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.continuous_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.continuous_P
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.integrable_mul_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.integrable_mul_D
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.tendsto_sf_dS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.tendsto_sf_dS
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.tendsto_sf_replace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.tendsto_sf_replace
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.w_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.w_symm
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.ae_D_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.ae_D_symm
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.ae_P_mul_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.ae_P_mul_D
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.continuous_cv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.continuous_cv
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.measurableSet_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.measurableSet_cone
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.continuous_physMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.continuous_physMat
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.trace_physMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.trace_physMat
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.measurable_physDensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.measurable_physDensity
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.ae_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.ae_good
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.physDensity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.physDensity_eq
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.ae_physDensity_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.ae_physDensity_nonneg
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.muPhys_compl_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.muPhys_compl_cone
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.muPhys_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.muPhys_lt_top
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.physDensity_antipode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.physDensity_antipode
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.dBformI_zero_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.dBformI_zero_H
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.stress_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.stress_identity
/-! ### `VacuumTransport/Microlocal/Gerard.lean` -/

/--
info: 'VacuumTransport.Microlocal.continuous_ofReal_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_ofReal_comp
/--
info: 'VacuumTransport.Microlocal.hasCompactSupport_ofReal_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hasCompactSupport_ofReal_comp
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lf_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lf_ofReal
/--
info: 'VacuumTransport.Microlocal.TentConvergent.tendsto_LR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.tendsto_LR
/--
info: 'VacuumTransport.Microlocal.TentConvergent.LR_congr_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.LR_congr_sphere
/--
info: 'VacuumTransport.Microlocal.TentConvergent.LR_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.LR_add_left
/--
info: 'VacuumTransport.Microlocal.TentConvergent.LR_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.LR_sub_left
/--
info: 'VacuumTransport.Microlocal.TentConvergent.LR_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.LR_smul_left
/--
info: 'VacuumTransport.Microlocal.TentConvergent.LR_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.LR_add_right
/--
info: 'VacuumTransport.Microlocal.TentConvergent.LR_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.LR_sub_right
/--
info: 'VacuumTransport.Microlocal.TentConvergent.LR_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.LR_smul_right
/--
info: 'VacuumTransport.Microlocal.TentConvergent.LR_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.LR_sum_right
/--
info: 'VacuumTransport.Microlocal.TentConvergent.LR_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.LR_zero_right
/--
info: 'VacuumTransport.Microlocal.TentConvergent.LR_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.LR_nonneg
/--
info: 'VacuumTransport.Microlocal.TentConvergent.abs_LR_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.abs_LR_le
/--
info: 'VacuumTransport.Microlocal.TentConvergent.abs_LR_le_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.abs_LR_le_bound
/--
info: 'VacuumTransport.Microlocal.continuous_tn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_tn
/--
info: 'VacuumTransport.Microlocal.tn_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tn_nonneg
/--
info: 'VacuumTransport.Microlocal.tn_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tn_le_one
/--
info: 'VacuumTransport.Microlocal.sum_tn_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_tn_sphere
/--
info: 'VacuumTransport.Microlocal.eventually_sqrt_mul_δn_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.eventually_sqrt_mul_δn_lt
/--
info: 'VacuumTransport.Microlocal.pS_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pS_near
/--
info: 'VacuumTransport.Microlocal.isCompact_K₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isCompact_K₁
/--
info: 'VacuumTransport.Microlocal.sl_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sl_of_mem
/--
info: 'VacuumTransport.Microlocal.sl_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sl_of_not_mem
/--
info: 'VacuumTransport.Microlocal.sl_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sl_eq_zero
/--
info: 'VacuumTransport.Microlocal.continuous_sl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_sl
/--
info: 'VacuumTransport.Microlocal.hasCompactSupport_sl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hasCompactSupport_sl
/--
info: 'VacuumTransport.Microlocal.sl_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sl_add
/--
info: 'VacuumTransport.Microlocal.sl_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sl_smul
/--
info: 'VacuumTransport.Microlocal.sl_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sl_nonneg
/--
info: 'VacuumTransport.Microlocal.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_cutoff
/--
info: 'VacuumTransport.Microlocal.exists_bound_Cc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_bound_Cc
/--
info: 'VacuumTransport.Microlocal.abs_sl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.abs_sl_le
/--
info: 'VacuumTransport.Microlocal.TentConvergent.A_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.A_add
/--
info: 'VacuumTransport.Microlocal.TentConvergent.A_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.A_smul
/--
info: 'VacuumTransport.Microlocal.TentConvergent.A_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.A_nonneg
/--
info: 'VacuumTransport.Microlocal.TentConvergent.abs_sum_LR_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.abs_sum_LR_le
/--
info: 'VacuumTransport.Microlocal.TentConvergent.LR_cutoff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.LR_cutoff_le
/--
info: 'VacuumTransport.Microlocal.TentConvergent.abs_A_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.abs_A_le
/--
info: 'VacuumTransport.Microlocal.TentConvergent.A_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.A_cauchy
/--
info: 'VacuumTransport.Microlocal.TentConvergent.tendsto_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.tendsto_A
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lam_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lam_add
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lam_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lam_smul
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lam_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lam_nonneg
/--
info: 'VacuumTransport.Microlocal.TentConvergent.abs_Lam_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.abs_Lam_le
/--
info: 'VacuumTransport.Microlocal.TentConvergent.LamP_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.LamP_apply
/--
info: 'VacuumTransport.Microlocal.prodCc_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.prodCc_apply
/--
info: 'VacuumTransport.Microlocal.sl_prodCc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sl_prodCc
/--
info: 'VacuumTransport.Microlocal.abs_sum_cS_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.abs_sum_cS_sub_le
/--
info: 'VacuumTransport.Microlocal.TentConvergent.Lam_prodCc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.Lam_prodCc
/--
info: 'VacuumTransport.Microlocal.hasCompactSupport_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hasCompactSupport_prod
/--
info: 'VacuumTransport.Microlocal.continuous_prod_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_prod_sph
/--
info: 'VacuumTransport.Microlocal.TentConvergent.integral_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.integral_measure
/--
info: 'VacuumTransport.Microlocal.TentConvergent.measure_univ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.measure_univ_le
/--
info: 'VacuumTransport.Microlocal.TentConvergent.integrable_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.integrable_prod
/--
info: 'VacuumTransport.Microlocal.TentConvergent.integral_prodCc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.integral_prodCc
/--
info: 'VacuumTransport.Microlocal.TentConvergent.tendsto_qf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.tendsto_qf
/--
info: 'VacuumTransport.Microlocal.TentConvergent.tendsto_op' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.tendsto_op
/--
info: 'VacuumTransport.Microlocal.exists_defectMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_defectMeasure
/--
info: 'VacuumTransport.Microlocal.exists_defectMeasure_op' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_defectMeasure_op
/--
info: 'VacuumTransport.Microlocal.qf_eq_sf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_eq_sf
/--
info: 'VacuumTransport.Microlocal.norm_sf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_sf_le
/--
info: 'VacuumTransport.Microlocal.qf_sum_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qf_sum_smul
/--
info: 'VacuumTransport.Microlocal.sf_polarization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sf_polarization
/--
info: 'VacuumTransport.Microlocal.exists_subseq_tendsto_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_subseq_tendsto_family
/--
info: 'VacuumTransport.Microlocal.WeaklyNull.sum_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.WeaklyNull.sum_smul
/--
info: 'VacuumTransport.Microlocal.FamilyTentConvergent.comb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.FamilyTentConvergent.comb
/--
info: 'VacuumTransport.Microlocal.exists_familyTentConvergent_subseq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_familyTentConvergent_subseq
/--
info: 'VacuumTransport.Microlocal.sum_single_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_single_add_smul
/--
info: 'VacuumTransport.Microlocal.sum_single_sub_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_single_sub_smul
/--
info: 'VacuumTransport.Microlocal.exists_matrixDefectMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_matrixDefectMeasure
/--
info: 'VacuumTransport.Microlocal.inner_op_eq_sum_sf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_op_eq_sum_sf
/--
info: 'VacuumTransport.Microlocal.tendsto_opMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_opMatrix
/-! ### `VacuumTransport/Microlocal/Localization.lean` -/

/--
info: 'VacuumTransport.Microlocal.TentConvergent.isDefectMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.TentConvergent.isDefectMeasure
/--
info: 'VacuumTransport.Microlocal.IsDefectMeasure.integrable_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsDefectMeasure.integrable_principal
/--
info: 'VacuumTransport.Microlocal.IsDefectMeasure.tendsto_op' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsDefectMeasure.tendsto_op
/--
info: 'VacuumTransport.Microlocal.IsDefectMeasure.ae_principal_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsDefectMeasure.ae_principal_eq_zero
/--
info: 'VacuumTransport.Microlocal.continuous_coord_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_coord_mul
/--
info: 'VacuumTransport.Microlocal.quadSym_op' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.quadSym_op
/--
info: 'VacuumTransport.Microlocal.quadSym_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.quadSym_sum
/--
info: 'VacuumTransport.Microlocal.quadSym_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.quadSym_principal
/--
info: 'VacuumTransport.Microlocal.IsDefectMeasure.ae_quad_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsDefectMeasure.ae_quad_eq_zero
/-! ### `VacuumTransport/Microlocal/Modulation.lean` -/

/--
info: 'VacuumTransport.Microlocal.norm_ewave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_ewave
/--
info: 'VacuumTransport.Microlocal.continuous_ewave₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_ewave₂
/--
info: 'VacuumTransport.Microlocal.continuous_ewave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_ewave
/--
info: 'VacuumTransport.Microlocal.bdd_ewave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bdd_ewave
/--
info: 'VacuumTransport.Microlocal.ewave_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ewave_eq_exp
/--
info: 'VacuumTransport.Microlocal.hasTemperateGrowth_ewave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hasTemperateGrowth_ewave
/--
info: 'VacuumTransport.Microlocal.ewave_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ewave_add_left
/--
info: 'VacuumTransport.Microlocal.coeFn_transL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coeFn_transL
/--
info: 'VacuumTransport.Microlocal.transL_toLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.transL_toLp
/--
info: 'VacuumTransport.Microlocal.transL_mulOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.transL_mulOp
/--
info: 'VacuumTransport.Microlocal.fourier_smulLeft_ewave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fourier_smulLeft_ewave
/--
info: 'VacuumTransport.Microlocal.mulOp_ewave_toLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mulOp_ewave_toLp
/--
info: 'VacuumTransport.Microlocal.FTL_toLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.FTL_toLp
/--
info: 'VacuumTransport.Microlocal.FTiL_toLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.FTiL_toLp
/--
info: 'VacuumTransport.Microlocal.FTL_mulOp_ewave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.FTL_mulOp_ewave
/--
info: 'VacuumTransport.Microlocal.FTL_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.FTL_injective
/--
info: 'VacuumTransport.Microlocal.fmult_comp_mulOp_ewave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fmult_comp_mulOp_ewave
/--
info: 'VacuumTransport.Microlocal.commutator_ewave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.commutator_ewave
/--
info: 'VacuumTransport.Microlocal.bdd_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bdd_schwartz
/--
info: 'VacuumTransport.Microlocal.schwartz_eq_integral_ewave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.schwartz_eq_integral_ewave
/--
info: 'VacuumTransport.Microlocal.inner_mulOp_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_mulOp_schwartz
/--
info: 'VacuumTransport.Microlocal.summable_fourierExpansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.summable_fourierExpansion
/-! ### `VacuumTransport/Microlocal/Operators.lean` -/

/--
info: 'VacuumTransport.Microlocal.WeaklyNull.map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.WeaklyNull.map
/--
info: 'VacuumTransport.Microlocal.WeaklyNull.comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.WeaklyNull.comp
/--
info: 'VacuumTransport.Microlocal.WeaklyNull.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.WeaklyNull.add
/--
info: 'VacuumTransport.Microlocal.WeaklyNull.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.WeaklyNull.smul
/--
info: 'VacuumTransport.Microlocal.WeaklyNull.sub_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.WeaklyNull.sub_of_tendsto
/--
info: 'VacuumTransport.Microlocal.WeaklyNull.norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.WeaklyNull.norm_le
/--
info: 'VacuumTransport.Microlocal.isCC_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isCC_zero
/--
info: 'VacuumTransport.Microlocal.IsCC.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsCC.add
/--
info: 'VacuumTransport.Microlocal.IsCC.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsCC.neg
/--
info: 'VacuumTransport.Microlocal.IsCC.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsCC.sub
/--
info: 'VacuumTransport.Microlocal.IsCC.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsCC.smul
/--
info: 'VacuumTransport.Microlocal.isCC_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isCC_sum
/--
info: 'VacuumTransport.Microlocal.IsCC.comp_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsCC.comp_left
/--
info: 'VacuumTransport.Microlocal.IsCC.comp_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsCC.comp_right
/--
info: 'VacuumTransport.Microlocal.IsCC.of_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsCC.of_approx
/--
info: 'VacuumTransport.Microlocal.IsCC.adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsCC.adjoint
/--
info: 'VacuumTransport.Microlocal.IsCC.inner_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsCC.inner_tendsto
/--
info: 'VacuumTransport.Microlocal.Bdd.memLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Bdd.memLp
/--
info: 'VacuumTransport.Microlocal.Bdd.of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Bdd.of_bound
/--
info: 'VacuumTransport.Microlocal.Bdd.const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Bdd.const
/--
info: 'VacuumTransport.Microlocal.Bdd.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Bdd.mul
/--
info: 'VacuumTransport.Microlocal.Bdd.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Bdd.add
/--
info: 'VacuumTransport.Microlocal.Bdd.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Bdd.neg
/--
info: 'VacuumTransport.Microlocal.Bdd.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Bdd.sub
/--
info: 'VacuumTransport.Microlocal.Bdd.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Bdd.smul
/--
info: 'VacuumTransport.Microlocal.Bdd.cconj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Bdd.cconj
/--
info: 'VacuumTransport.Microlocal.Bdd.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Bdd.sum
/--
info: 'VacuumTransport.Microlocal.mulOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mulOp_apply
/--
info: 'VacuumTransport.Microlocal.coeFn_mulOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coeFn_mulOp
/--
info: 'VacuumTransport.Microlocal.mulOp_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mulOp_ext
/--
info: 'VacuumTransport.Microlocal.norm_mulOp_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_mulOp_apply_le
/--
info: 'VacuumTransport.Microlocal.norm_mulOp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_mulOp_le
/--
info: 'VacuumTransport.Microlocal.mulOp_congr_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mulOp_congr_ae
/--
info: 'VacuumTransport.Microlocal.mulOp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mulOp_mul
/--
info: 'VacuumTransport.Microlocal.mulOp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mulOp_add
/--
info: 'VacuumTransport.Microlocal.mulOp_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mulOp_sub
/--
info: 'VacuumTransport.Microlocal.mulOp_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mulOp_const
/--
info: 'VacuumTransport.Microlocal.mulOp_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mulOp_one
/--
info: 'VacuumTransport.Microlocal.mulOp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mulOp_smul
/--
info: 'VacuumTransport.Microlocal.mulOp_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mulOp_sum
/--
info: 'VacuumTransport.Microlocal.inner_mulOp_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_mulOp_left
/--
info: 'VacuumTransport.Microlocal.inner_mulOp_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_mulOp_right
/--
info: 'VacuumTransport.Microlocal.adjoint_mulOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.adjoint_mulOp
/--
info: 'VacuumTransport.Microlocal.inner_mulOp_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_mulOp_self_eq
/--
info: 'VacuumTransport.Microlocal.re_inner_mulOp_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.re_inner_mulOp_nonneg
/--
info: 'VacuumTransport.Microlocal.im_inner_mulOp_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.im_inner_mulOp_eq_zero
/--
info: 'VacuumTransport.Microlocal.FTiL_FTL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.FTiL_FTL
/--
info: 'VacuumTransport.Microlocal.FTL_FTiL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.FTL_FTiL
/--
info: 'VacuumTransport.Microlocal.adjoint_FTL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.adjoint_FTL
/--
info: 'VacuumTransport.Microlocal.adjoint_FTiL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.adjoint_FTiL
/--
info: 'VacuumTransport.Microlocal.inner_FTL_FTL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_FTL_FTL
/--
info: 'VacuumTransport.Microlocal.inner_FTiL_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_FTiL_right
/--
info: 'VacuumTransport.Microlocal.fmult_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fmult_apply
/--
info: 'VacuumTransport.Microlocal.FTL_fmult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.FTL_fmult
/--
info: 'VacuumTransport.Microlocal.norm_fmult_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_fmult_le
/--
info: 'VacuumTransport.Microlocal.fmult_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fmult_mul
/--
info: 'VacuumTransport.Microlocal.fmult_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fmult_add
/--
info: 'VacuumTransport.Microlocal.fmult_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fmult_sub
/--
info: 'VacuumTransport.Microlocal.fmult_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fmult_const
/--
info: 'VacuumTransport.Microlocal.fmult_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fmult_one
/--
info: 'VacuumTransport.Microlocal.fmult_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fmult_smul
/--
info: 'VacuumTransport.Microlocal.fmult_congr_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fmult_congr_ae
/--
info: 'VacuumTransport.Microlocal.fmult_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fmult_sum
/--
info: 'VacuumTransport.Microlocal.adjoint_fmult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.adjoint_fmult
/--
info: 'VacuumTransport.Microlocal.inner_fmult_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_fmult_right
/--
info: 'VacuumTransport.Microlocal.re_inner_fmult_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.re_inner_fmult_nonneg
/--
info: 'VacuumTransport.Microlocal.im_inner_fmult_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.im_inner_fmult_eq_zero
/--
info: 'VacuumTransport.Microlocal.inner_mulOp_real_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_mulOp_real_swap
/-! ### `VacuumTransport/Microlocal/Partition.lean` -/

/--
info: 'VacuumTransport.Microlocal.hat_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hat_nonneg
/--
info: 'VacuumTransport.Microlocal.hat_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hat_le_one
/--
info: 'VacuumTransport.Microlocal.continuous_hat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_hat
/--
info: 'VacuumTransport.Microlocal.abs_lt_one_of_hat_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.abs_lt_one_of_hat_ne_zero
/--
info: 'VacuumTransport.Microlocal.hat_sub_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hat_sub_int
/--
info: 'VacuumTransport.Microlocal.sum_hat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_hat_eq
/--
info: 'VacuumTransport.Microlocal.sum_hat_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_hat_le_one
/--
info: 'VacuumTransport.Microlocal.sum_hat_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_hat_eq_one
/--
info: 'VacuumTransport.Microlocal.gridPt_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.gridPt_apply
/--
info: 'VacuumTransport.Microlocal.tent_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tent_nonneg
/--
info: 'VacuumTransport.Microlocal.tent_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tent_le_one
/--
info: 'VacuumTransport.Microlocal.continuous_tent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_tent
/--
info: 'VacuumTransport.Microlocal.sum_tent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_tent
/--
info: 'VacuumTransport.Microlocal.sum_tent_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_tent_le_one
/--
info: 'VacuumTransport.Microlocal.sum_tent_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_tent_nonneg
/--
info: 'VacuumTransport.Microlocal.sum_tent_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_tent_eq_one
/--
info: 'VacuumTransport.Microlocal.abs_coord_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.abs_coord_le_norm
/--
info: 'VacuumTransport.Microlocal.abs_sub_lt_of_tent_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.abs_sub_lt_of_tent_ne_zero
/--
info: 'VacuumTransport.Microlocal.norm_le_sqrt_mul_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_le_sqrt_mul_of_abs_le
/--
info: 'VacuumTransport.Microlocal.norm_sub_gridPt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_sub_gridPt_le
/--
info: 'VacuumTransport.Microlocal.norm_interp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_interp_le
/--
info: 'VacuumTransport.Microlocal.norm_sub_interp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_sub_interp_le
/--
info: 'VacuumTransport.Microlocal.norm_interpS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_interpS_le
/--
info: 'VacuumTransport.Microlocal.norm_sub_interpS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_sub_interpS_le
/-! ### `VacuumTransport/Microlocal/PlaneWaveWitness.lean` -/

/--
info: 'VacuumTransport.Microlocal.tendsto_norm_mulOp_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_norm_mulOp_zero
/--
info: 'VacuumTransport.Microlocal.tendsto_normalize_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_normalize_shift
/--
info: 'VacuumTransport.Microlocal.tendsto_homExt_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_homExt_shift
/--
info: 'VacuumTransport.Microlocal.tendsto_fmult_modulated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_fmult_modulated
/--
info: 'VacuumTransport.Microlocal.conj_ewave_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.conj_ewave_mul
/--
info: 'VacuumTransport.Microlocal.inner_mulOp_ewave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_mulOp_ewave
/--
info: 'VacuumTransport.Microlocal.tendsto_integral_ewave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_integral_ewave
/--
info: 'VacuumTransport.Microlocal.AsymEq.of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.AsymEq.of_eq
/--
info: 'VacuumTransport.Microlocal.AsymEq.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.AsymEq.symm
/--
info: 'VacuumTransport.Microlocal.AsymEq.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.AsymEq.trans
/--
info: 'VacuumTransport.Microlocal.AsymEq.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.AsymEq.add
/--
info: 'VacuumTransport.Microlocal.AsymEq.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.AsymEq.sub
/--
info: 'VacuumTransport.Microlocal.AsymEq.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.AsymEq.smul
/--
info: 'VacuumTransport.Microlocal.AsymEq.map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.AsymEq.map
/--
info: 'VacuumTransport.Microlocal.AsymEq.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.AsymEq.sum
/--
info: 'VacuumTransport.Microlocal.AsymEq.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.AsymEq.bounded
/--
info: 'VacuumTransport.Microlocal.sf_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sf_add_smul
/--
info: 'VacuumTransport.Microlocal.tendsto_sf_sub_of_asymEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_sf_sub_of_asymEq
/--
info: 'VacuumTransport.Microlocal.norm_modBump_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_modBump_le
/--
info: 'VacuumTransport.Microlocal.inner_modBump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_modBump
/--
info: 'VacuumTransport.Microlocal.tendsto_sf_modBump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_sf_modBump
/--
info: 'VacuumTransport.Microlocal.tendsto_sf_twoMode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_sf_twoMode
/--
info: 'VacuumTransport.Microlocal.toLp_smul_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.toLp_smul_schwartz
/--
info: 'VacuumTransport.Microlocal.toLp_add_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.toLp_add_schwartz
/--
info: 'VacuumTransport.Microlocal.dS_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dS_smul
/--
info: 'VacuumTransport.Microlocal.dS_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dS_add
/--
info: 'VacuumTransport.Microlocal.lam_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.lam_smul
/--
info: 'VacuumTransport.Microlocal.modBump_eq_toLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.modBump_eq_toLp
/--
info: 'VacuumTransport.Microlocal.dS_smulLeft_ewave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dS_smulLeft_ewave
/--
info: 'VacuumTransport.Microlocal.cosWave_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.cosWave_apply
/--
info: 'VacuumTransport.Microlocal.toLp_dS_cosWave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.toLp_dS_cosWave
/--
info: 'VacuumTransport.Microlocal.cosWave_rem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.cosWave_rem
/--
info: 'VacuumTransport.Microlocal.asymEq_dS_cosWave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.asymEq_dS_cosWave
/--
info: 'VacuumTransport.Microlocal.sum_mul_normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_mul_normalize
/--
info: 'VacuumTransport.Microlocal.asymEq_lam_cosWave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.asymEq_lam_cosWave
/--
info: 'VacuumTransport.Microlocal.tk_mul_sk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tk_mul_sk
/--
info: 'VacuumTransport.Microlocal.tendsto_tk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_tk
/--
info: 'VacuumTransport.Microlocal.tendsto_sk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_sk
/--
info: 'VacuumTransport.Microlocal.planeWave_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.planeWave_apply
/--
info: 'VacuumTransport.Microlocal.norm_twoMode_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_twoMode_le
/--
info: 'VacuumTransport.Microlocal.tendsto_sf_of_asymEq_twoMode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_sf_of_asymEq_twoMode
/--
info: 'VacuumTransport.Microlocal.asymEq_dS_planeWave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.asymEq_dS_planeWave
/--
info: 'VacuumTransport.Microlocal.asymEq_lam_planeWave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.asymEq_lam_planeWave
/--
info: 'VacuumTransport.Microlocal.tendsto_sf_dS_planeWave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_sf_dS_planeWave
/--
info: 'VacuumTransport.Microlocal.tendsto_sf_lam_planeWave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_sf_lam_planeWave
/--
info: 'VacuumTransport.Microlocal.integral_mul_eq_of_boxTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integral_mul_eq_of_boxTest
/--
info: 'VacuumTransport.Microlocal.xi0_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.xi0_apply
/--
info: 'VacuumTransport.Microlocal.xi0_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.xi0_ne_zero
/--
info: 'VacuumTransport.Microlocal.norm_xi0_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_xi0_sq
/--
info: 'VacuumTransport.Microlocal.ETT_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ETT_apply
/--
info: 'VacuumTransport.Microlocal.ettE_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ettE_symm
/--
info: 'VacuumTransport.Microlocal.ettE_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ettE_ne_zero
/--
info: 'VacuumTransport.Microlocal.contrI_ETT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.contrI_ETT
/--
info: 'VacuumTransport.Microlocal.trbI_ETT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trbI_ETT
/--
info: 'VacuumTransport.Microlocal.ipbI_ETT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ipbI_ETT
/--
info: 'VacuumTransport.Microlocal.cv_xi0_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.cv_xi0_apply
/--
info: 'VacuumTransport.Microlocal.qbI_xi0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qbI_xi0
/--
info: 'VacuumTransport.Microlocal.bdotI_zero_right'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bdotI_zero_right'
/--
info: 'VacuumTransport.Microlocal.bdotI_zero_left'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bdotI_zero_left'
/--
info: 'VacuumTransport.Microlocal.Pform_xi0_ETT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Pform_xi0_ETT
/--
info: 'VacuumTransport.Microlocal.bdotI_bmat_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bdotI_bmat_mulVec
/--
info: 'VacuumTransport.Microlocal.dP_ETT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dP_ETT
/--
info: 'VacuumTransport.Microlocal.toLp_cosWave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.toLp_cosWave
/--
info: 'VacuumTransport.Microlocal.toLp_pwH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.toLp_pwH
/--
info: 'VacuumTransport.Microlocal.norm_toLp_pwH_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_toLp_pwH_le
/--
info: 'VacuumTransport.Microlocal.bumpMass_ofReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bumpMass_ofReal_mul
/--
info: 'VacuumTransport.Microlocal.pw_m6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pw_m6
/--
info: 'VacuumTransport.Microlocal.pw_first_var' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pw_first_var
/--
info: 'VacuumTransport.Microlocal.norm_om0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_om0
/--
info: 'VacuumTransport.Microlocal.integrable_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integrable_normSq
/--
info: 'VacuumTransport.Microlocal.integral_pwSpatial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integral_pwSpatial
/--
info: 'VacuumTransport.Microlocal.integral_pwRef_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integral_pwRef_prod
/--
info: 'VacuumTransport.Microlocal.ae_pwRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ae_pwRef
/--
info: 'VacuumTransport.Microlocal.pw_MD_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pw_MD_box
/--
info: 'VacuumTransport.Microlocal.exists_bound_dP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_bound_dP
/--
info: 'VacuumTransport.Microlocal.measurable_pwF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.measurable_pwF
/--
info: 'VacuumTransport.Microlocal.norm_pwF_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_pwF_le
/--
info: 'VacuumTransport.Microlocal.indicator_physDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.indicator_physDensity
/--
info: 'VacuumTransport.Microlocal.pwF_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwF_contract
/--
info: 'VacuumTransport.Microlocal.muPhys_planeWave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.muPhys_planeWave
/--
info: 'VacuumTransport.Microlocal.norm_pwH_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_pwH_apply_le
/--
info: 'VacuumTransport.Microlocal.tendstoUniformly_pwH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendstoUniformly_pwH
/--
info: 'VacuumTransport.Microlocal.tendsto_inner_modBump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_inner_modBump
/--
info: 'VacuumTransport.Microlocal.tendsto_inner_dS_pwH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tendsto_inner_dS_pwH
/--
info: 'VacuumTransport.Microlocal.pwSpatial_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwSpatial_apply
/--
info: 'VacuumTransport.Microlocal.pwRef_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwRef_univ
/--
info: 'VacuumTransport.Microlocal.muPhys_planeWave_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.muPhys_planeWave_univ
/--
info: 'VacuumTransport.Microlocal.integral_normSq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integral_normSq_pos
/--
info: 'VacuumTransport.Microlocal.muPhys_planeWave_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.muPhys_planeWave_ne_zero
/--
info: 'VacuumTransport.Microlocal.muPhys_planeWave_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.muPhys_planeWave_box
/--
info: 'VacuumTransport.Microlocal.muPhys_planeWave_compl_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.muPhys_planeWave_compl_cone
/--
info: 'VacuumTransport.Microlocal.planeWave_P_mul_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.planeWave_P_mul_D
/--
info: 'VacuumTransport.Microlocal.neg_dqMetric_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.neg_dqMetric_smul_one
/--
info: 'VacuumTransport.Microlocal.planeWave_stress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.planeWave_stress
/--
info: 'VacuumTransport.Microlocal.planeWave_einstein_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.planeWave_einstein_nonneg
/--
info: 'VacuumTransport.Microlocal.planeWave_transport_of_null_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.planeWave_transport_of_null_invariant
/--
info: 'VacuumTransport.Microlocal.bracketForm_zero4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bracketForm_zero4
/--
info: 'VacuumTransport.Microlocal.planeWaveTransport_vacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.planeWaveTransport_vacuum
/--
info: 'VacuumTransport.Microlocal.pwBumpFun_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwBumpFun_contDiff
/--
info: 'VacuumTransport.Microlocal.pwBumpFun_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwBumpFun_hasCompactSupport
/--
info: 'VacuumTransport.Microlocal.pwBump_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwBump_apply
/--
info: 'VacuumTransport.Microlocal.pwBump_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwBump_ne_zero
/--
info: 'VacuumTransport.Microlocal.exists_nontrivial_planeWave_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_nontrivial_planeWave_defect
/-! ### `VacuumTransport/Microlocal/Symbols.lean` -/

/--
info: 'VacuumTransport.Microlocal.norm_normalize_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_normalize_sub_le
/--
info: 'VacuumTransport.Microlocal.homExt_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_of_ne
/--
info: 'VacuumTransport.Microlocal.homExt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_zero
/--
info: 'VacuumTransport.Microlocal.norm_normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_normalize
/--
info: 'VacuumTransport.Microlocal.normalize_mem_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.normalize_mem_sphere
/--
info: 'VacuumTransport.Microlocal.homExt_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_smul
/--
info: 'VacuumTransport.Microlocal.homExt_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_of_norm_eq_one
/--
info: 'VacuumTransport.Microlocal.homExt_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_congr
/--
info: 'VacuumTransport.Microlocal.homExt_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_add
/--
info: 'VacuumTransport.Microlocal.homExt_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_sub
/--
info: 'VacuumTransport.Microlocal.homExt_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_mul
/--
info: 'VacuumTransport.Microlocal.homExt_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_const_mul
/--
info: 'VacuumTransport.Microlocal.homExt_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_conj
/--
info: 'VacuumTransport.Microlocal.homExt_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_sum
/--
info: 'VacuumTransport.Microlocal.homExt_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.homExt_ofReal
/--
info: 'VacuumTransport.Microlocal.measurable_homExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.measurable_homExt
/--
info: 'VacuumTransport.Microlocal.bddAbove_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bddAbove_sphere
/--
info: 'VacuumTransport.Microlocal.supS_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.supS_nonneg
/--
info: 'VacuumTransport.Microlocal.norm_le_supS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_le_supS
/--
info: 'VacuumTransport.Microlocal.supS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.supS_le
/--
info: 'VacuumTransport.Microlocal.norm_homExt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_homExt_le
/--
info: 'VacuumTransport.Microlocal.bdd_homExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bdd_homExt
/--
info: 'VacuumTransport.Microlocal.norm_fmult_homExt_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_fmult_homExt_sub_le
/--
info: 'VacuumTransport.Microlocal.norm_fmult_homExt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_fmult_homExt_le
/--
info: 'VacuumTransport.Microlocal.slowlyVarying_homExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.slowlyVarying_homExt
/--
info: 'VacuumTransport.Microlocal.S0Symbol.toFun_eq_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.S0Symbol.toFun_eq_principal
/--
info: 'VacuumTransport.Microlocal.S0Symbol.bdd_χ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.S0Symbol.bdd_χ
/--
info: 'VacuumTransport.Microlocal.S0Symbol.norm_op_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.S0Symbol.norm_op_le
/--
info: 'VacuumTransport.Microlocal.S0Symbol.op_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.S0Symbol.op_single
/--
info: 'VacuumTransport.Microlocal.S0Symbol.principal_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.S0Symbol.principal_single
/--
info: 'VacuumTransport.Microlocal.S0Symbol.mulOp_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.S0Symbol.mulOp_comm
/--
info: 'VacuumTransport.Microlocal.S0Symbol.isCC_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.S0Symbol.isCC_commutator
/--
info: 'VacuumTransport.Microlocal.S0Symbol.sum_mul_ι' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.S0Symbol.sum_mul_ι
/--
info: 'VacuumTransport.Microlocal.S0Symbol.principal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.S0Symbol.principal_mul
/--
info: 'VacuumTransport.Microlocal.S0Symbol.isCC_op_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.S0Symbol.isCC_op_mul
/--
info: 'VacuumTransport.Microlocal.S0Symbol.principal_conjSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.S0Symbol.principal_conjSym
/--
info: 'VacuumTransport.Microlocal.S0Symbol.isCC_op_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.S0Symbol.isCC_op_adjoint
/-! ### `VacuumTransport/Microlocal/Theorem1.lean` -/

/--
info: 'VacuumTransport.Microlocal.continuous_toPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_toPair
/--
info: 'VacuumTransport.Microlocal.isFiniteMeasure_traceMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isFiniteMeasure_traceMeasure
/--
info: 'VacuumTransport.Microlocal.ae_traceMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ae_traceMeasure
/--
info: 'VacuumTransport.Microlocal.ae_euclid_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ae_euclid_unit
/--
info: 'VacuumTransport.Microlocal.sum_single_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_single_smul_eq
/--
info: 'VacuumTransport.Microlocal.HarmonicPDEHypothesis.continuous_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.HarmonicPDEHypothesis.continuous_inv
/--
info: 'VacuumTransport.Microlocal.HarmonicPDEHypothesis.continuous_ginvE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.HarmonicPDEHypothesis.continuous_ginvE
/--
info: 'VacuumTransport.Microlocal.HarmonicPDEHypothesis.exists_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.HarmonicPDEHypothesis.exists_defect
/--
info: 'VacuumTransport.Microlocal.HarmonicPDEHypothesis.strictMono_φ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.HarmonicPDEHypothesis.strictMono_φ
/--
info: 'VacuumTransport.Microlocal.HarmonicPDEHypothesis.isDefectMeasure_ν' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.HarmonicPDEHypothesis.isDefectMeasure_ν
/--
info: 'VacuumTransport.Microlocal.HarmonicPDEHypothesis.null_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.HarmonicPDEHypothesis.null_support
/--
info: 'VacuumTransport.Microlocal.HarmonicPDEHypothesis.transport_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.HarmonicPDEHypothesis.transport_equation
/--
info: 'VacuumTransport.Microlocal.HarmonicPDEHypothesis.stress_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.HarmonicPDEHypothesis.stress_form
/-! ### `VacuumTransport/Microlocal/TwoVariationsM8.lean` -/

/--
info: 'VacuumTransport.Microlocal.isBilinArr_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isBilinArr_bracket
/--
info: 'VacuumTransport.Microlocal.trace_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_bracket
/--
info: 'VacuumTransport.Microlocal.two_inner_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.two_inner_comm
/--
info: 'VacuumTransport.Microlocal.M8Expansion.cPair_lim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.M8Expansion.cPair_lim
/--
info: 'VacuumTransport.Microlocal.M8Expansion.m8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.M8Expansion.m8
/--
info: 'VacuumTransport.Microlocal.GaugeFreeVacuumTransport.transport_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeVacuumTransport.transport_limit
/--
info: 'VacuumTransport.Microlocal.GaugeFreeVacuumTransport.vacuum_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeVacuumTransport.vacuum_transport
/--
info: 'VacuumTransport.Microlocal.dS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dS_zero
/--
info: 'VacuumTransport.Microlocal.toLp_schwartz_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.toLp_schwartz_zero
/--
info: 'VacuumTransport.Microlocal.commut_zero_op' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.commut_zero_op
/--
info: 'VacuumTransport.Microlocal.bracketForm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bracketForm_zero
/--
info: 'VacuumTransport.Microlocal.witness_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.witness_transport
/-! ### `VacuumTransport/MultiscaleLimits.lean` -/

/--
info: 'VacuumTransport.holder_exponent_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.holder_exponent_threshold
/--
info: 'VacuumTransport.bad_exponent_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bad_exponent_neg
/--
info: 'VacuumTransport.holder_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.holder_triple
/--
info: 'VacuumTransport.cap_exponent_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cap_exponent_pos
/--
info: 'VacuumTransport.cap_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cap_count
/--
info: 'VacuumTransport.tendsto_zero_of_eventually_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_zero_of_eventually_abs_le
/--
info: 'VacuumTransport.exists_small_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_small_rpow
/--
info: 'VacuumTransport.flat_cubic_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.flat_cubic_tendsto_zero
/--
info: 'VacuumTransport.good_ball_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.good_ball_small
/--
info: 'VacuumTransport.cubic_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubic_tendsto_zero
/-! ### `VacuumTransport/ProjectedRicci.lean` -/

/--
info: 'VacuumTransport.edot_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.edot_comm
/--
info: 'VacuumTransport.edot_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.edot_add_left
/--
info: 'VacuumTransport.edot_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.edot_sub_left
/--
info: 'VacuumTransport.edot_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.edot_smul_left
/--
info: 'VacuumTransport.edot_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.edot_add_right
/--
info: 'VacuumTransport.edot_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.edot_sub_right
/--
info: 'VacuumTransport.edot_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.edot_smul_right
/--
info: 'VacuumTransport.emv_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.emv_add
/--
info: 'VacuumTransport.emv_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.emv_sub
/--
info: 'VacuumTransport.emv_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.emv_smul
/--
info: 'VacuumTransport.emv_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.emv_sym
/--
info: 'VacuumTransport.nsq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.nsq_pos
/--
info: 'VacuumTransport.frob_sym_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frob_sym_right
/--
info: 'VacuumTransport.vRec_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vRec_add
/--
info: 'VacuumTransport.vRec_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vRec_smul
/--
info: 'VacuumTransport.vRec_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vRec_sub
/--
info: 'VacuumTransport.Gproj_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Gproj_add
/--
info: 'VacuumTransport.Gproj_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Gproj_smul
/--
info: 'VacuumTransport.Gproj_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Gproj_sub
/--
info: 'VacuumTransport.Rproj_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Rproj_add
/--
info: 'VacuumTransport.Rproj_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Rproj_smul
/--
info: 'VacuumTransport.Rproj_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Rproj_sub
/--
info: 'VacuumTransport.Rproj_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Rproj_neg
/--
info: 'VacuumTransport.vRec_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vRec_sym
/--
info: 'VacuumTransport.Gproj_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Gproj_gauge
/--
info: 'VacuumTransport.Rproj_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Rproj_gauge
/--
info: 'VacuumTransport.Gproj_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Gproj_idem
/--
info: 'VacuumTransport.Rproj_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Rproj_idem
/--
info: 'VacuumTransport.emv_Rproj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.emv_Rproj
/--
info: 'VacuumTransport.Rproj_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Rproj_isSymm
/--
info: 'VacuumTransport.frob_Rproj_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frob_Rproj_gauge
/--
info: 'VacuumTransport.Rproj_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Rproj_eq_zero_iff
/--
info: 'VacuumTransport.projected_ricci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.projected_ricci
/--
info: 'VacuumTransport.q_Rproj_eq_QL_Pop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.q_Rproj_eq_QL_Pop
/--
info: 'VacuumTransport.tendsto_q_Rproj_of_tendsto_Pop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_q_Rproj_of_tendsto_Pop
/--
info: 'VacuumTransport.qb_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.qb_add
/--
info: 'VacuumTransport.null_triangle_collinear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.null_triangle_collinear
/--
info: 'VacuumTransport.euler_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.euler_homogeneous
/--
info: 'VacuumTransport.hasFDerivAt_odd_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasFDerivAt_odd_neg
/--
info: 'VacuumTransport.antipodal_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.antipodal_sum_zero
/--
info: 'VacuumTransport.antipodal_value_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.antipodal_value_zero
/--
info: 'VacuumTransport.antipodal_deriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.antipodal_deriv_zero
/--
info: 'VacuumTransport.antipodal_isBigO_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.antipodal_isBigO_plus
/--
info: 'VacuumTransport.antipodal_isBigO_minus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.antipodal_isBigO_minus
/-! ### `VacuumTransport/SeparatedSubprincipal.lean` -/

/--
info: 'VacuumTransport.m12_interpolation_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.m12_interpolation_exponent
/--
info: 'VacuumTransport.holder_interp_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.holder_interp_step
/--
info: 'VacuumTransport.M12_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M12_tendsto_zero
/--
info: 'VacuumTransport.shell_exponent' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.shell_exponent
/--
info: 'VacuumTransport.shell_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.shell_term
/--
info: 'VacuumTransport.shell_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.shell_summable
/--
info: 'VacuumTransport.shell_term_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.shell_term_summable
/--
info: 'VacuumTransport.capTheta_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capTheta_spec
/--
info: 'VacuumTransport.cap_count_power' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cap_count_power
/--
info: 'VacuumTransport.cap_interpolation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cap_interpolation_bound
/--
info: 'VacuumTransport.direction_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.direction_transfer
/--
info: 'VacuumTransport.direction_transfer_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.direction_transfer_euclidean
/--
info: 'VacuumTransport.direction_transfer_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.direction_transfer_dyadic
/--
info: 'VacuumTransport.isCompact_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isCompact_annulus
/--
info: 'VacuumTransport.annulus_subset_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.annulus_subset_ne
/--
info: 'VacuumTransport.closedBall_unit_subset_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.closedBall_unit_subset_annulus
/--
info: 'VacuumTransport.fderiv_lipschitz_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fderiv_lipschitz_annulus
/--
info: 'VacuumTransport.taylor_two_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.taylor_two_unit
/--
info: 'VacuumTransport.unit_sphere_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.unit_sphere_bounds
/--
info: 'VacuumTransport.sep_symbol_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sep_symbol_quotient
/--
info: 'VacuumTransport.IsBilinCov.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsBilinCov.expand
/--
info: 'VacuumTransport.IsBilinCov.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsBilinCov.bound
/--
info: 'VacuumTransport.IsBilinCov.zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsBilinCov.zero_right
/--
info: 'VacuumTransport.IsBilinCov.zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsBilinCov.zero_left
/--
info: 'VacuumTransport.IsBilinCov.neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsBilinCov.neg_right
/--
info: 'VacuumTransport.IsBilinCov.neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsBilinCov.neg_left
/--
info: 'VacuumTransport.IsBilinCov.smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsBilinCov.smul_smul
/--
info: 'VacuumTransport.quot_scalar_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.quot_scalar_bound
/--
info: 'VacuumTransport.IsBilinCov.quotient_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsBilinCov.quotient_bound
/--
info: 'VacuumTransport.isBilin_dBformI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isBilin_dBformI
/--
info: 'VacuumTransport.dMetricP_g_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dMetricP_g_smul
/--
info: 'VacuumTransport.Vhat_g_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Vhat_g_zero_left
/--
info: 'VacuumTransport.Vhat_g_zero_left_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Vhat_g_zero_left_unit
/--
info: 'VacuumTransport.Vhat_separated_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Vhat_separated_quotient
/--
info: 'VacuumTransport.separated_symbol_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.separated_symbol_limit
/--
info: 'VacuumTransport.Pform_g_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_g_add
/--
info: 'VacuumTransport.isBilin_dP_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isBilin_dP_g
/--
info: 'VacuumTransport.Pform_g_eq_half_dP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_g_eq_half_dP
/--
info: 'VacuumTransport.Pform_g_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_g_smul
/--
info: 'VacuumTransport.Pform_g_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_g_neg
/--
info: 'VacuumTransport.M21_symmetrization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M21_symmetrization
/--
info: 'VacuumTransport.M21_zeroth_order_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M21_zeroth_order_cancel
/--
info: 'VacuumTransport.m21_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.m21_scalar
/--
info: 'VacuumTransport.M21_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M21_expansion
/--
info: 'VacuumTransport.exists_M12_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_M12_witness
/--
info: 'VacuumTransport.exists_cap_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_cap_witness
/--
info: 'VacuumTransport.exists_odd_homogeneous_symbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_odd_homogeneous_symbol
/--
info: 'VacuumTransport.exists_direction_transfer_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_direction_transfer_witness
/-! ### `VacuumTransport/ShrinkingBallConcrete.lean` -/

/--
info: 'VacuumTransport.contDiff_latTheta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_latTheta
/--
info: 'VacuumTransport.latTheta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.latTheta_nonneg
/--
info: 'VacuumTransport.latTheta_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.latTheta_le_one
