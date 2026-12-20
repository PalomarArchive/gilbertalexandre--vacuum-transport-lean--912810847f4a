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
# Complete axiom audit (VacuumTransport, shard 1/3)

Every exported `theorem` and `lemma` in this library is checked with `#guard_msgs in #print axioms`
to ensure it depends only on a subset of Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

public section

/-! ### `VacuumTransport/ActionHessian.lean` -/

/--
info: 'VacuumTransport.η_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.η_mul_self
/--
info: 'VacuumTransport.η_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.η_zero
/--
info: 'VacuumTransport.η_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.η_ne_zero
/--
info: 'VacuumTransport.bdot_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_comm
/--
info: 'VacuumTransport.bdot_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_add_left
/--
info: 'VacuumTransport.bdot_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_add_right
/--
info: 'VacuumTransport.bdot_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_sub_left
/--
info: 'VacuumTransport.bdot_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_sub_right
/--
info: 'VacuumTransport.bdot_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_smul_left
/--
info: 'VacuumTransport.bdot_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_smul_right
/--
info: 'VacuumTransport.bdot_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_neg_left
/--
info: 'VacuumTransport.bdot_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_neg_right
/--
info: 'VacuumTransport.bdot_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_zero_left
/--
info: 'VacuumTransport.bdot_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_zero_right
/--
info: 'VacuumTransport.contr_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_add_left
/--
info: 'VacuumTransport.contr_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_sub_left
/--
info: 'VacuumTransport.contr_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_smul_left
/--
info: 'VacuumTransport.contr_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_neg_left
/--
info: 'VacuumTransport.contr_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_add_right
/--
info: 'VacuumTransport.contr_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_sub_right
/--
info: 'VacuumTransport.contr_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_smul_right
/--
info: 'VacuumTransport.contr_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_neg_right
/--
info: 'VacuumTransport.contr_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_zero_left
/--
info: 'VacuumTransport.contr_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_zero_right
/--
info: 'VacuumTransport.trb_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_add
/--
info: 'VacuumTransport.trb_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_sub
/--
info: 'VacuumTransport.trb_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_smul
/--
info: 'VacuumTransport.trb_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_neg
/--
info: 'VacuumTransport.trb_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_zero
/--
info: 'VacuumTransport.ipb_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_comm
/--
info: 'VacuumTransport.ipb_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_add_left
/--
info: 'VacuumTransport.ipb_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_sub_left
/--
info: 'VacuumTransport.ipb_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_smul_left
/--
info: 'VacuumTransport.ipb_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_add_right
/--
info: 'VacuumTransport.ipb_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_sub_right
/--
info: 'VacuumTransport.ipb_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_smul_right
/--
info: 'VacuumTransport.ipb_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_zero_left
/--
info: 'VacuumTransport.ipb_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_zero_right
/--
info: 'VacuumTransport.sym_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sym_add_right
/--
info: 'VacuumTransport.sym_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sym_add_left
/--
info: 'VacuumTransport.sym_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sym_sub_right
/--
info: 'VacuumTransport.sym_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sym_sub_left
/--
info: 'VacuumTransport.sym_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sym_smul_right
/--
info: 'VacuumTransport.sym_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sym_smul_left
/--
info: 'VacuumTransport.sym_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sym_neg_right
/--
info: 'VacuumTransport.sym_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sym_neg_left
/--
info: 'VacuumTransport.sym_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sym_zero_right
/--
info: 'VacuumTransport.sym_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sym_zero_left
/--
info: 'VacuumTransport.sym_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sym_comm
/--
info: 'VacuumTransport.sym_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sym_isSymm
/--
info: 'VacuumTransport.isSymm_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isSymm_add
/--
info: 'VacuumTransport.isSymm_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isSymm_sub
/--
info: 'VacuumTransport.isSymm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isSymm_smul
/--
info: 'VacuumTransport.contr_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_sym
/--
info: 'VacuumTransport.trb_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_sym
/--
info: 'VacuumTransport.bdot_contr_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_contr_swap
/--
info: 'VacuumTransport.ipb_sym_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_sym_left
/--
info: 'VacuumTransport.ipb_sym_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_sym_right
/--
info: 'VacuumTransport.frob_Pop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frob_Pop
/--
info: 'VacuumTransport.Pform_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_symm
/--
info: 'VacuumTransport.frob_Pop_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frob_Pop_symm
/--
info: 'VacuumTransport.Pop_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_isSymm
/--
info: 'VacuumTransport.Pform_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_add_left
/--
info: 'VacuumTransport.Pform_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_sub_left
/--
info: 'VacuumTransport.Pform_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_smul_left
/--
info: 'VacuumTransport.Pform_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_add_right
/--
info: 'VacuumTransport.Pform_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_sub_right
/--
info: 'VacuumTransport.Pform_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_smul_right
/--
info: 'VacuumTransport.Pop_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_add
/--
info: 'VacuumTransport.Pop_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_sub
/--
info: 'VacuumTransport.Pop_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_smul
/--
info: 'VacuumTransport.Pop_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_zero
/--
info: 'VacuumTransport.Pop_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_gauge
/--
info: 'VacuumTransport.Pform_gauge_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_gauge_left
/--
info: 'VacuumTransport.Pform_gauge_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_gauge_right
/--
info: 'VacuumTransport.Pform_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_line
/--
info: 'VacuumTransport.hasDerivAt_Pform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_Pform
/--
info: 'VacuumTransport.dP_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_self
/--
info: 'VacuumTransport.dP_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_comm
/--
info: 'VacuumTransport.dP_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_symm
/--
info: 'VacuumTransport.dP_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_add_left
/--
info: 'VacuumTransport.dP_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_sub_left
/--
info: 'VacuumTransport.dP_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_smul_left
/--
info: 'VacuumTransport.dP_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_add_right
/--
info: 'VacuumTransport.dP_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_sub_right
/--
info: 'VacuumTransport.dP_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_smul_right
/--
info: 'VacuumTransport.dP_add_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_add_dir
/--
info: 'VacuumTransport.dP_sub_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_sub_dir
/--
info: 'VacuumTransport.dP_smul_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_smul_dir
/--
info: 'VacuumTransport.dP_neg_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_neg_base
/--
info: 'VacuumTransport.dP_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_gauge
/--
info: 'VacuumTransport.η_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.η_cases
/--
info: 'VacuumTransport.trb_bmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_bmat
/--
info: 'VacuumTransport.raise_raise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.raise_raise
/--
info: 'VacuumTransport.raise_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.raise_neg
/--
info: 'VacuumTransport.raise_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.raise_add
/--
info: 'VacuumTransport.raise_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.raise_smul
/--
info: 'VacuumTransport.raise_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.raise_zero
/--
info: 'VacuumTransport.trRevInv_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trRevInv_neg
/--
info: 'VacuumTransport.trRevInv_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trRevInv_add
/--
info: 'VacuumTransport.trRevInv_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trRevInv_smul
/--
info: 'VacuumTransport.trRevInv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trRevInv_zero
/--
info: 'VacuumTransport.trRev_trRevInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trRev_trRevInv
/--
info: 'VacuumTransport.trRevInv_trRev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trRevInv_trRev
/--
info: 'VacuumTransport.trb_Ric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_Ric
/--
info: 'VacuumTransport.Pop_eq_neg_raise_trRev_Ric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_eq_neg_raise_trRev_Ric
/--
info: 'VacuumTransport.Ric_eq_neg_trRevInv_raise_Pop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ric_eq_neg_trRevInv_raise_Pop
/--
info: 'VacuumTransport.Pop_eq_zero_iff_Ric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_eq_zero_iff_Ric
/--
info: 'VacuumTransport.two_Ric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.two_Ric
/--
info: 'VacuumTransport.decomp_offcone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.decomp_offcone
/--
info: 'VacuumTransport.kernel_offcone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kernel_offcone
/--
info: 'VacuumTransport.qb_eq_sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.qb_eq_sum_sq
/--
info: 'VacuumTransport.time_ne_zero_of_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.time_ne_zero_of_null
/--
info: 'VacuumTransport.Ucirc_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ucirc_row
/--
info: 'VacuumTransport.Ucirc_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ucirc_isSymm
/--
info: 'VacuumTransport.Ucirc_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ucirc_col
/--
info: 'VacuumTransport.Pop_Ucirc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_Ucirc
/--
info: 'VacuumTransport.Ucirc_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ucirc_decomp
/--
info: 'VacuumTransport.Ucirc_trace_transverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ucirc_trace_transverse
/--
info: 'VacuumTransport.dP_null_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_null_kernel
/--
info: 'VacuumTransport.ipb_Ucirc_eq_sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_Ucirc_eq_sum_sq
/--
info: 'VacuumTransport.ipb_Ucirc_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_Ucirc_nonneg
/--
info: 'VacuumTransport.ipb_Ucirc_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_Ucirc_eq_zero_iff
/--
info: 'VacuumTransport.sum3_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum3_rev
/--
info: 'VacuumTransport.ggDensity_eq_half_Pform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ggDensity_eq_half_Pform
/--
info: 'VacuumTransport.ipb_raise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_raise
/--
info: 'VacuumTransport.ipb_Pop_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_Pop_symm
/--
info: 'VacuumTransport.η_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.η_four
/--
info: 'VacuumTransport.qb_ξ4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.qb_ξ4
/--
info: 'VacuumTransport.Pop_TT₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_TT₁
/--
info: 'VacuumTransport.Pop_TT₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_TT₂
/--
info: 'VacuumTransport.kerParam_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kerParam_injective
/--
info: 'VacuumTransport.range_kerParam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.range_kerParam
/--
info: 'VacuumTransport.finrank_nullKernel4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.finrank_nullKernel4
/-! ### `VacuumTransport/AntipodalAndEL.lean` -/

/--
info: 'VacuumTransport.Microlocal.fourier_conj_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fourier_conj_eq
/--
info: 'VacuumTransport.Microlocal.fourier_conj_antipode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fourier_conj_antipode
/--
info: 'VacuumTransport.Microlocal.measurePreserving_neg_Rm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.measurePreserving_neg_Rm
/--
info: 'VacuumTransport.Microlocal.ae_comp_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ae_comp_neg
/--
info: 'VacuumTransport.Microlocal.coeFn_reflL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coeFn_reflL
/--
info: 'VacuumTransport.Microlocal.coeFn_star_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coeFn_star_L2
/--
info: 'VacuumTransport.Microlocal.star_add_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.star_add_L2
/--
info: 'VacuumTransport.Microlocal.norm_star_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_star_L2
/--
info: 'VacuumTransport.Microlocal.continuous_star_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_star_L2
/--
info: 'VacuumTransport.Microlocal.inner_star_star_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_star_star_L2
/--
info: 'VacuumTransport.Microlocal.star_eq_self_of_ae_im' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.star_eq_self_of_ae_im
/--
info: 'VacuumTransport.Microlocal.FTL_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.FTL_star
/--
info: 'VacuumTransport.Microlocal.star_FTiL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.star_FTiL
/--
info: 'VacuumTransport.Microlocal.Bdd.antipode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Bdd.antipode
/--
info: 'VacuumTransport.Microlocal.star_fmult_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.star_fmult_star
/--
info: 'VacuumTransport.Microlocal.star_mulOp_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.star_mulOp_star
/--
info: 'VacuumTransport.Microlocal.conj_homExt_conj_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.conj_homExt_conj_neg
/--
info: 'VacuumTransport.Microlocal.sf_antipode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sf_antipode
/--
info: 'VacuumTransport.Microlocal.inner_mulL_antipode_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inner_mulL_antipode_real
/--
info: 'VacuumTransport.Microlocal.integrable_conj_C' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integrable_conj_C
/--
info: 'VacuumTransport.Microlocal.matrixDefect_antipodal_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.matrixDefect_antipodal_conj
/--
info: 'VacuumTransport.Microlocal.exists_bound_sph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_bound_sph
/--
info: 'VacuumTransport.Microlocal.tentInterp_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tentInterp_approx
/--
info: 'VacuumTransport.Microlocal.continuous_tentInterp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_tentInterp
/--
info: 'VacuumTransport.Microlocal.tentInterp_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.tentInterp_eq_zero
/--
info: 'VacuumTransport.Microlocal.continuous_sph_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_sph_eval
/--
info: 'VacuumTransport.Microlocal.continuous_sph_eval_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_sph_eval_neg
/--
info: 'VacuumTransport.Microlocal.matrixDefect_antipodal_conj_cont' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.matrixDefect_antipodal_conj_cont
/--
info: 'VacuumTransport.Microlocal.integrable_bdd_cont_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integrable_bdd_cont_mul
/--
info: 'VacuumTransport.Microlocal.matrixDefect_antipodal_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.matrixDefect_antipodal_re
/--
info: 'VacuumTransport.Microlocal.im_dS_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.im_dS_eq_zero
/--
info: 'VacuumTransport.Microlocal.star_toLp_dS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.star_toLp_dS
/--
info: 'VacuumTransport.Microlocal.star_sum_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.star_sum_L2
/--
info: 'VacuumTransport.Microlocal.conj_neg_rzS_mult' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.conj_neg_rzS_mult
/--
info: 'VacuumTransport.Microlocal.star_lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.star_lam
/--
info: 'VacuumTransport.Microlocal.ae_im_eq_zero_of_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ae_im_eq_zero_of_star
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.bdotI_neg_left'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.bdotI_neg_left'
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.bdotI_neg_right'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.bdotI_neg_right'
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.contrI_neg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.contrI_neg'
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.dP_g_neg_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.dP_g_neg_neg
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.physCoef_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.physCoef_neg
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.continuous_physCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.continuous_physCoef
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.ae_physDensity_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.ae_physDensity_eq
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.integral_muPhys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.integral_muPhys
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.physMeasure_even_of_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.physMeasure_even_of_real
/--
info: 'VacuumTransport.Microlocal.ChrA_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ChrA_single
/--
info: 'VacuumTransport.Microlocal.symM_GHG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symM_GHG
/--
info: 'VacuumTransport.Microlocal.sum_G_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_G_H
/--
info: 'VacuumTransport.Microlocal.sum_GH_G' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_GH_G
/--
info: 'VacuumTransport.Microlocal.sum4_first_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum4_first_last
/--
info: 'VacuumTransport.Microlocal.sum3_first_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum3_first_last
/--
info: 'VacuumTransport.Microlocal.sum4_sw12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum4_sw12
/--
info: 'VacuumTransport.Microlocal.sum4_sw23' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum4_sw23
/--
info: 'VacuumTransport.Microlocal.sum4_sw34' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum4_sw34
/--
info: 'VacuumTransport.Microlocal.flux_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.flux_closed
/--
info: 'VacuumTransport.Microlocal.hasDerivAt_fluxC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hasDerivAt_fluxC
/--
info: 'VacuumTransport.Microlocal.flux_var' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.flux_var
/--
info: 'VacuumTransport.Microlocal.ELJet.chrA_GHG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.chrA_GHG
/--
info: 'VacuumTransport.Microlocal.ELJet.KChr_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.KChr_symm
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_chr_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_chr_trace
/--
info: 'VacuumTransport.Microlocal.ELJet.Q2_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.Q2_self_eq
/--
info: 'VacuumTransport.Microlocal.ELJet.Q2tri_N_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.Q2tri_N_eq
/--
info: 'VacuumTransport.Microlocal.ELJet.Q2tri_G1_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.Q2tri_G1_eq
/--
info: 'VacuumTransport.Microlocal.ELJet.Q2tri_G2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.Q2tri_G2_eq
/--
info: 'VacuumTransport.Microlocal.ELJet.Q2var_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.Q2var_neg
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_tau_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_tau_flux
/--
info: 'VacuumTransport.Microlocal.ELJet.B_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.B_entry
/--
info: 'VacuumTransport.Microlocal.ELJet.mul_HG_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.mul_HG_entry
/--
info: 'VacuumTransport.Microlocal.ELJet.GHB_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.GHB_entry
/--
info: 'VacuumTransport.Microlocal.ELJet.BHG_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.BHG_entry
/--
info: 'VacuumTransport.Microlocal.ELJet.trace_BH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.trace_BH
/--
info: 'VacuumTransport.Microlocal.ELJet.chr_dChrJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.chr_dChrJ
/--
info: 'VacuumTransport.Microlocal.ELJet.trChr_dChrJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.trChr_dChrJ
/--
info: 'VacuumTransport.Microlocal.ELJet.symM_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.symM_B
/--
info: 'VacuumTransport.Microlocal.ELJet.dflux_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.dflux_decomp
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_BHG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_BHG
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_R1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_R1
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_R2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_R2
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_R3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_R3
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_R4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_R4
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_R5a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_R5a
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_R5b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_R5b
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_D1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_D1
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_D2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_D2
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_D3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_D3
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_D4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_D4
/--
info: 'VacuumTransport.Microlocal.ELJet.c2_eq_c6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.c2_eq_c6
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_M_RicJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_M_RicJ
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_N_RicJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_N_RicJ
/--
info: 'VacuumTransport.Microlocal.ELJet.sum_G_RicJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELJet.sum_G_RicJ
/--
info: 'VacuumTransport.Microlocal.ELjet_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ELjet_eq
/--
info: 'VacuumTransport.Microlocal.jetEL_eq_ELjet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.jetEL_eq_ELjet
/--
info: 'VacuumTransport.Microlocal.mul_single_mul_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mul_single_mul_apply
/--
info: 'VacuumTransport.Microlocal.trace_mul_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_mul_single
/--
info: 'VacuumTransport.Microlocal.ricF_eq_ricJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ricF_eq_ricJ
/--
info: 'VacuumTransport.Microlocal.symM_single_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symM_single_add
/--
info: 'VacuumTransport.Microlocal.coordEL_symm_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coordEL_symm_jet
/--
info: 'VacuumTransport.Microlocal.coordEL_symm_eq_neg_einstein' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coordEL_symm_eq_neg_einstein
/--
info: 'VacuumTransport.Microlocal.coordEL_diag_eq_neg_einstein' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coordEL_diag_eq_neg_einstein
/--
info: 'VacuumTransport.Microlocal.coord_vacuum_implies_coordEL_symm_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coord_vacuum_implies_coordEL_symm_zero
/--
info: 'VacuumTransport.Microlocal.coordEL_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coordEL_add_eq
/--
info: 'VacuumTransport.Microlocal.ricci_flat_implies_M6_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ricci_flat_implies_M6_symm
/-! ### `VacuumTransport/CoordinateEinsteinM6M8.lean` -/

/--
info: 'VacuumTransport.Microlocal.symPart_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symPart_apply
/--
info: 'VacuumTransport.Microlocal.symPart_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symPart_isSymm
/--
info: 'VacuumTransport.Microlocal.symPart_of_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symPart_of_isSymm
/--
info: 'VacuumTransport.Microlocal.symPart_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symPart_add
/--
info: 'VacuumTransport.Microlocal.symPart_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symPart_smul
/--
info: 'VacuumTransport.Microlocal.IsBilinArr.symForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.IsBilinArr.symForm
/--
info: 'VacuumTransport.Microlocal.symForm_of_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symForm_of_isSymm
/--
info: 'VacuumTransport.Microlocal.symCoefMat_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symCoefMat_apply
/--
info: 'VacuumTransport.Microlocal.col_eq_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.col_eq_mulVec
/--
info: 'VacuumTransport.Microlocal.isSymVec_col_of_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isSymVec_col_of_range
/--
info: 'VacuumTransport.Microlocal.isSymVec_mulVec_of_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isSymVec_mulVec_of_col
/--
info: 'VacuumTransport.Microlocal.symCoefMat_mulVec_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symCoefMat_mulVec_apply
/--
info: 'VacuumTransport.Microlocal.Pform_g_symPart_Eu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Pform_g_symPart_Eu
/--
info: 'VacuumTransport.Microlocal.symCoefMat_Pform_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symCoefMat_Pform_mulVec
/--
info: 'VacuumTransport.Microlocal.symCoefMat_Pform_mulVec_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symCoefMat_Pform_mulVec_eq_zero_iff
/--
info: 'VacuumTransport.Microlocal.symCoefMat_Pform_mul_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symCoefMat_Pform_mul_eq_zero_iff
/--
info: 'VacuumTransport.Microlocal.kernel_of_symCoefMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.kernel_of_symCoefMat
/--
info: 'VacuumTransport.Microlocal.coefMat_Pform_mul_eq_zero_imp_sym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coefMat_Pform_mul_eq_zero_imp_sym
/--
info: 'VacuumTransport.Microlocal.trace_coefMat_eq_trace_symCoefMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_coefMat_eq_trace_symCoefMat
/--
info: 'VacuumTransport.Microlocal.trace_symCoefMat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_symCoefMat_eq
/--
info: 'VacuumTransport.Microlocal.trace_dMetricP_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_dMetricP_sym
/--
info: 'VacuumTransport.Microlocal.trace_dP_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_dP_sym
/--
info: 'VacuumTransport.Microlocal.screen_trace_nonneg_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.screen_trace_nonneg_sym
/--
info: 'VacuumTransport.Microlocal.trace_bracket_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.trace_bracket_sym
/--
info: 'VacuumTransport.Microlocal.rgU_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.rgU_isSymm
/--
info: 'VacuumTransport.Microlocal.isSymVec_rgVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isSymVec_rgVec
/--
info: 'VacuumTransport.Microlocal.rgD_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.rgD_mulVec
/--
info: 'VacuumTransport.Microlocal.rgD_isSymVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.rgD_isSymVec
/--
info: 'VacuumTransport.Microlocal.rgD_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.rgD_posSemidef
/--
info: 'VacuumTransport.Microlocal.smul_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.smul_sym
/--
info: 'VacuumTransport.Microlocal.reArr_col_rgD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.reArr_col_rgD
/--
info: 'VacuumTransport.Microlocal.imArr_col_rgD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.imArr_col_rgD
/--
info: 'VacuumTransport.Microlocal.Pop_g_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Pop_g_gauge
/--
info: 'VacuumTransport.Microlocal.rgXi_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.rgXi_ne_zero
/--
info: 'VacuumTransport.Microlocal.qb_rgXi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.qb_rgXi
/--
info: 'VacuumTransport.Microlocal.Pform_E12_rgU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Pform_E12_rgU
/--
info: 'VacuumTransport.Microlocal.pure_gauge_regression_Minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pure_gauge_regression_Minkowski
/--
info: 'VacuumTransport.Microlocal.pdv_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pdv_const
/--
info: 'VacuumTransport.Microlocal.dgF_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dgF_const
/--
info: 'VacuumTransport.Microlocal.ChrF_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ChrF_const
/--
info: 'VacuumTransport.Microlocal.RicF_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.RicF_const
/--
info: 'VacuumTransport.Microlocal.EinUpF_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.EinUpF_const
/--
info: 'VacuumTransport.Microlocal.coordEinsteinFunc_minkowski_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coordEinsteinFunc_minkowski_eq_zero
/--
info: 'VacuumTransport.Microlocal.Pform_g_eq_sum_BformI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Pform_g_eq_sum_BformI
/--
info: 'VacuumTransport.Microlocal.Pform_g_symPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Pform_g_symPart_eq
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.weaklyNull_w' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.weaklyNull_w
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.continuous_symCoefB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.continuous_symCoefB
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.continuous_dBformI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.continuous_dBformI
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.continuous_Psym_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.continuous_Psym_entry
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.integrable_mul_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.integrable_mul_D
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.tendsto_sf_dS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.tendsto_sf_dS
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.w_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.w_symm
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.ae_D_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.ae_D_symm
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.ae_Psym_mul_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.ae_Psym_mul_D
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.measurableSet_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.measurableSet_cone
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.continuous_physMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.continuous_physMat
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.trace_physMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.trace_physMat
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.measurable_physDensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.measurable_physDensity
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.ae_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.ae_good
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.physDensity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.physDensity_eq
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.ae_physDensity_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.ae_physDensity_nonneg
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.muPhys_compl_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.muPhys_compl_cone
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.muPhys_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.muPhys_lt_top
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.defectStress_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.defectStress_identity
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.symPart_Eu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.symPart_Eu
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.symCoefB_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.symCoefB_eq
/--
info: 'VacuumTransport.Microlocal.SymGaugeFreeData.sf_comb4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.SymGaugeFreeData.sf_comb4
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.toSym_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.toSym_g
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.toSym_MD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.toSym_MD
/--
info: 'VacuumTransport.Microlocal.GaugeFreeData.toSym_muPhys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeData.toSym_muPhys
/--
info: 'VacuumTransport.Microlocal.gaugeFree_stress_from_einstein' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.gaugeFree_stress_from_einstein
/--
info: 'VacuumTransport.Microlocal.neg_dqMetric_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.neg_dqMetric_eq
/--
info: 'VacuumTransport.Microlocal.pwCut_mul_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwCut_mul_normSq
/--
info: 'VacuumTransport.Microlocal.planeWave_defectStress_ne_coordEinstein' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.planeWave_defectStress_ne_coordEinstein
/--
info: 'VacuumTransport.Microlocal.metricDeriv_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.metricDeriv_isSymm
/--
info: 'VacuumTransport.Microlocal.cotPt_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.cotPt_mem
/--
info: 'VacuumTransport.Microlocal.continuous_cotPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_cotPt
/--
info: 'VacuumTransport.Microlocal.isOpen_cot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isOpen_cot
/--
info: 'VacuumTransport.Microlocal.continuous_fderiv_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_fderiv_sym
/--
info: 'VacuumTransport.Microlocal.continuous_symAx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_symAx
/--
info: 'VacuumTransport.Microlocal.continuous_symAξ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_symAξ
/--
info: 'VacuumTransport.Microlocal.continuous_metricDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_metricDeriv
/--
info: 'VacuumTransport.Microlocal.fderiv_sym_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fderiv_sym_eq_zero
/--
info: 'VacuumTransport.Microlocal.continuous_exactBracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuous_exactBracket
/--
info: 'VacuumTransport.Microlocal.exactBracket_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exactBracket_eq_zero
/--
info: 'VacuumTransport.Microlocal.integrable_exactBracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integrable_exactBracket
/--
info: 'VacuumTransport.Microlocal.integral_trace_bracket_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integral_trace_bracket_sym
/--
info: 'VacuumTransport.Microlocal.GaugeFreeTransportExact.integrable_bracket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeTransportExact.integrable_bracket
/--
info: 'VacuumTransport.Microlocal.GaugeFreeTransportExact.transport_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeTransportExact.transport_limit
/--
info: 'VacuumTransport.Microlocal.GaugeFreeTransportExact.vacuum_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.GaugeFreeTransportExact.vacuum_transport
/--
info: 'VacuumTransport.Microlocal.swapL_apply0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.swapL_apply0
/--
info: 'VacuumTransport.Microlocal.swapL_apply1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.swapL_apply1
/--
info: 'VacuumTransport.Microlocal.swapL_swapL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.swapL_swapL
/--
info: 'VacuumTransport.Microlocal.norm_swapL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_swapL
/--
info: 'VacuumTransport.Microlocal.pwSymFun_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwSymFun_contDiff
/--
info: 'VacuumTransport.Microlocal.pwBumpFun_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwBumpFun_eq_zero
/--
info: 'VacuumTransport.Microlocal.pwSymFun_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwSymFun_eq_zero
/--
info: 'VacuumTransport.Microlocal.pwSymFun_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwSymFun_hasCompactSupport
/--
info: 'VacuumTransport.Microlocal.pwSym_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwSym_apply
/--
info: 'VacuumTransport.Microlocal.pwSym_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwSym_swap
/--
info: 'VacuumTransport.Microlocal.norm_x0pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.norm_x0pt
/--
info: 'VacuumTransport.Microlocal.pwBumpFun_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwBumpFun_eq_one
/--
info: 'VacuumTransport.Microlocal.pwSym_x0pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwSym_x0pt
/--
info: 'VacuumTransport.Microlocal.pwSym_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwSym_ne_zero
/--
info: 'VacuumTransport.Microlocal.dL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dL_apply
/--
info: 'VacuumTransport.Microlocal.dL_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dL_swap
/--
info: 'VacuumTransport.Microlocal.contDiff_phiS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.contDiff_phiS
/--
info: 'VacuumTransport.Microlocal.phiS_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.phiS_swap
/--
info: 'VacuumTransport.Microlocal.phiS_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.phiS_eq_zero
/--
info: 'VacuumTransport.Microlocal.contDiff_fBad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.contDiff_fBad
/--
info: 'VacuumTransport.Microlocal.isExactTransportSymbol_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isExactTransportSymbol_prod
/--
info: 'VacuumTransport.Microlocal.isExactTransportSymbol_aGood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isExactTransportSymbol_aGood
/--
info: 'VacuumTransport.Microlocal.isExactTransportSymbol_aBad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.isExactTransportSymbol_aBad
/--
info: 'VacuumTransport.Microlocal.symAx_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symAx_prod
/--
info: 'VacuumTransport.Microlocal.metricDeriv_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.metricDeriv_minkowski
/--
info: 'VacuumTransport.Microlocal.exactBracket_prod_eta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exactBracket_prod_eta
/--
info: 'VacuumTransport.Microlocal.om0_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.om0_apply
/--
info: 'VacuumTransport.Microlocal.om0'_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.om0'_apply
/--
info: 'VacuumTransport.Microlocal.inv_norm_xi0_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.inv_norm_xi0_sq
/--
info: 'VacuumTransport.Microlocal.sum_eta_om' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.sum_eta_om
/--
info: 'VacuumTransport.Microlocal.exactBracket_aGood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exactBracket_aGood
/--
info: 'VacuumTransport.Microlocal.exactBracket_aBad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exactBracket_aBad
/--
info: 'VacuumTransport.Microlocal.symAξ_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.symAξ_prod
/--
info: 'VacuumTransport.Microlocal.integral_planeWave_muPhys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integral_planeWave_muPhys
/--
info: 'VacuumTransport.Microlocal.swapL_single0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.swapL_single0
/--
info: 'VacuumTransport.Microlocal.swapL_single1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.swapL_single1
/--
info: 'VacuumTransport.Microlocal.fderiv_phiS_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fderiv_phiS_swap
/--
info: 'VacuumTransport.Microlocal.integral_good_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integral_good_eq_zero
/--
info: 'VacuumTransport.Microlocal.phiS_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.phiS_eventuallyEq
/--
info: 'VacuumTransport.Microlocal.fderiv_phiS_x0pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fderiv_phiS_x0pt
/--
info: 'VacuumTransport.Microlocal.dL_x0pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dL_x0pt
/--
info: 'VacuumTransport.Microlocal.dL_single0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dL_single0
/--
info: 'VacuumTransport.Microlocal.dL_single1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dL_single1
/--
info: 'VacuumTransport.Microlocal.phiS_x0pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.phiS_x0pt
/--
info: 'VacuumTransport.Microlocal.fBad_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.fBad_eventuallyEq
/--
info: 'VacuumTransport.Microlocal.bad_integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.bad_integrand
/--
info: 'VacuumTransport.Microlocal.pwSymData_muPhys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwSymData_muPhys
/--
info: 'VacuumTransport.Microlocal.pwSymData_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwSymData_g
/--
info: 'VacuumTransport.Microlocal.pwSymData_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pwSymData_C1
/--
info: 'VacuumTransport.Microlocal.integral_exactBracket_aGood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integral_exactBracket_aGood
/--
info: 'VacuumTransport.Microlocal.integral_exactBracket_aBad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.integral_exactBracket_aBad
/--
info: 'VacuumTransport.Microlocal.planeWave_null_transport_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.planeWave_null_transport_witness
/--
info: 'VacuumTransport.Microlocal.planeWave_bad_symbol_transport_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.planeWave_bad_symbol_transport_fails
/--
info: 'VacuumTransport.Microlocal.matAbs_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.matAbs_nonneg
/--
info: 'VacuumTransport.Microlocal.dRem_add_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dRem_add_dir
/--
info: 'VacuumTransport.Microlocal.dRem_smul_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dRem_smul_dir
/--
info: 'VacuumTransport.Microlocal.mat_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.mat_eq_sum
/--
info: 'VacuumTransport.Microlocal.abs_linMat_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.abs_linMat_le
/--
info: 'VacuumTransport.Microlocal.firstVar_remainder_uniform_V' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.firstVar_remainder_uniform_V
/--
info: 'VacuumTransport.Microlocal.Cform_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Cform_smul_left
/--
info: 'VacuumTransport.Microlocal.Cform_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Cform_smul_right
/--
info: 'VacuumTransport.Microlocal.lin_arr_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.lin_arr_expand
/--
info: 'VacuumTransport.Microlocal.hasDerivAt_Cform_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hasDerivAt_Cform_path
/--
info: 'VacuumTransport.Microlocal.hasDerivAt_Cform_arrPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.hasDerivAt_Cform_arrPath
/--
info: 'VacuumTransport.Microlocal.coordDiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coordDiv_eq
/--
info: 'VacuumTransport.Microlocal.pdv_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.pdv_add
/--
info: 'VacuumTransport.Microlocal.dgF_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dgF_add
/--
info: 'VacuumTransport.Microlocal.ddgF_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.ddgF_add
/--
info: 'VacuumTransport.Microlocal.contDiff_add_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.contDiff_add_entries
/--
info: 'VacuumTransport.Microlocal.coord_divergence_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coord_divergence_identity
/--
info: 'VacuumTransport.Microlocal.coordF_eq_Fpt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coordF_eq_Fpt
/--
info: 'VacuumTransport.Microlocal.continuousAt_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuousAt_of_shift
/--
info: 'VacuumTransport.Microlocal.exists_bound_on_invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.exists_bound_on_invertible
/--
info: 'VacuumTransport.Microlocal.continuousAt_dCform_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuousAt_dCform_entry
/--
info: 'VacuumTransport.Microlocal.continuousAt_Cform_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.continuousAt_Cform_entry
/--
info: 'VacuumTransport.Microlocal.arrAbs_unitArr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.arrAbs_unitArr
/--
info: 'VacuumTransport.Microlocal.matAbs_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.matAbs_single
/--
info: 'VacuumTransport.Microlocal.matAbs_le_arrAbs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.matAbs_le_arrAbs
/--
info: 'VacuumTransport.Microlocal.dCform_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.dCform_uniform_bound
/--
info: 'VacuumTransport.Microlocal.Cform_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Cform_uniform_bound
/--
info: 'VacuumTransport.Microlocal.Fpt_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.Fpt_uniform_bound
/--
info: 'VacuumTransport.Microlocal.coord_vacuum_divergence_form_M6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Microlocal.coord_vacuum_divergence_form_M6
/-! ### `VacuumTransport/CotangentAndMain.lean` -/

/--
info: 'VacuumTransport.clm_apply_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.clm_apply_eq_sum
/--
info: 'VacuumTransport.vec_apply_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vec_apply_eq_sum
/--
info: 'VacuumTransport.fderiv_prod_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fderiv_prod_split
/--
info: 'VacuumTransport.sum_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_contract
/--
info: 'VacuumTransport.sum_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_second
/--
info: 'VacuumTransport.bracket_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bracket_core
/--
info: 'VacuumTransport.hasFDerivAt_cotangentLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasFDerivAt_cotangentLift
/--
info: 'VacuumTransport.lift_partials' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lift_partials
/--
info: 'VacuumTransport.poissonBracket_cotangentLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.poissonBracket_cotangentLift
/--
info: 'VacuumTransport.qForm_cotangentLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.qForm_cotangentLift
/--
info: 'VacuumTransport.null_iff_cotangentLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.null_iff_cotangentLift
/--
info: 'VacuumTransport.cotangentLift_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cotangentLift_smul
/--
info: 'VacuumTransport.homog_two_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.homog_two_unit
/--
info: 'VacuumTransport.unit_realization_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.unit_realization_weight
/--
info: 'VacuumTransport.continuous_cotangentLift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_cotangentLift
/--
info: 'VacuumTransport.measurable_poissonBracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_poissonBracket
/--
info: 'VacuumTransport.bracket_integral_chart_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bracket_integral_chart_invariant
/--
info: 'VacuumTransport.transport_chart_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.transport_chart_invariant
/--
info: 'VacuumTransport.effStress_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.effStress_pair
/--
info: 'VacuumTransport.mat_pairing_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mat_pairing_frame
/--
info: 'VacuumTransport.isFutureCausal_iff_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isFutureCausal_iff_frame
/--
info: 'VacuumTransport.minkowski_time_pairing_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.minkowski_time_pairing_nonneg
/--
info: 'VacuumTransport.minkowski_dominant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.minkowski_dominant
/--
info: 'VacuumTransport.nullDust_stress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.nullDust_stress
/--
info: 'VacuumTransport.stress_dominant_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.stress_dominant_integral
/--
info: 'VacuumTransport.HarmonicMicrolocalHypothesis.transport_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.HarmonicMicrolocalHypothesis.transport_equation
/--
info: 'VacuumTransport.HarmonicMicrolocalHypothesis.stress_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.HarmonicMicrolocalHypothesis.stress_form
/--
info: 'VacuumTransport.qForm_const_partials' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.qForm_const_partials
/--
info: 'VacuumTransport.poissonBracket_qForm_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.poissonBracket_qForm_const
/--
info: 'VacuumTransport.sqrt_two_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sqrt_two_inv_sq
/--
info: 'VacuumTransport.xiHat_euclid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.xiHat_euclid
/--
info: 'VacuumTransport.qb_g_xiHat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.qb_g_xiHat
/--
info: 'VacuumTransport.xiHat_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.xiHat_zero
/--
info: 'VacuumTransport.xiHat_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.xiHat_ne_zero
/--
info: 'VacuumTransport.uRay_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.uRay_zero
/--
info: 'VacuumTransport.uRay_norm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.uRay_norm_pos
/--
info: 'VacuumTransport.continuous_rayCurve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_rayCurve
/--
info: 'VacuumTransport.rayMeasure_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rayMeasure_snd
/--
info: 'VacuumTransport.rayMeasure_finite_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rayMeasure_finite_compact
/--
info: 'VacuumTransport.rayMeasure_bracket_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rayMeasure_bracket_zero
/--
info: 'VacuumTransport.exists_transport_symbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_transport_symbol
/--
info: 'VacuumTransport.exists_null_dust_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_null_dust_witness
/-! ### `VacuumTransport/Counterexamples.lean` -/

/--
info: 'VacuumTransport.Control1.s_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.s_sq
/--
info: 'VacuumTransport.Control1.η4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.η4
/--
info: 'VacuumTransport.Control1.qb_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.qb_e
/--
info: 'VacuumTransport.Control1.qb_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.qb_n
/--
info: 'VacuumTransport.Control1.bdot_e_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.bdot_e_n
/--
info: 'VacuumTransport.Control1.contr_H_e' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.contr_H_e
/--
info: 'VacuumTransport.Control1.contr_E_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.contr_E_n
/--
info: 'VacuumTransport.Control1.trb_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.trb_H
/--
info: 'VacuumTransport.Control1.trb_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.trb_E
/--
info: 'VacuumTransport.Control1.Pop_e_H' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.Pop_e_H
/--
info: 'VacuumTransport.Control1.Pop_n_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.Pop_n_E
/--
info: 'VacuumTransport.Control1.ipb_E_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.ipb_E_E
/--
info: 'VacuumTransport.Control1.beat_mixed_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.beat_mixed_pairing
/--
info: 'VacuumTransport.Control1.beat_psi_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.beat_psi_pairing
/--
info: 'VacuumTransport.Control1.beat_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.beat_nonzero
/--
info: 'VacuumTransport.Control1.Pop_shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.Pop_shifted
/--
info: 'VacuumTransport.Control1.nsq_shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.nsq_shifted
/--
info: 'VacuumTransport.Control1.normalized_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.normalized_bound
/--
info: 'VacuumTransport.Control1.unnormalized_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.unnormalized_entry
/--
info: 'VacuumTransport.Control1.control1_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control1.control1_limits
/--
info: 'VacuumTransport.Control2.Pop_c_W' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control2.Pop_c_W
/--
info: 'VacuumTransport.Control2.Pop_b0_W_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control2.Pop_b0_W_entry
/--
info: 'VacuumTransport.Control2.Pop_b0_W_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control2.Pop_b0_W_ne_zero
/--
info: 'VacuumTransport.Control2.Pop_b0_W_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control2.Pop_b0_W_linear
/--
info: 'VacuumTransport.Control3.single_two_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control3.single_two_add
/--
info: 'VacuumTransport.Control3.H4_eq_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control3.H4_eq_coeff
/--
info: 'VacuumTransport.Control3.coeff_X_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control3.coeff_X_sq_mul
/--
info: 'VacuumTransport.Control3.H4_kills_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control3.H4_kills_ideal
/--
info: 'VacuumTransport.Control3.sq_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control3.sq_expand
/--
info: 'VacuumTransport.Control3.H4_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control3.H4_obstruction
/--
info: 'VacuumTransport.Control3.H4_obstruction_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Control3.H4_obstruction_ne_zero
/-! ### `VacuumTransport/EinsteinExpansion.lean` -/

/--
info: 'VacuumTransport.ChrA_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ChrA_add
/--
info: 'VacuumTransport.Q2_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2_add_left
/--
info: 'VacuumTransport.Q2_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2_add_right
/--
info: 'VacuumTransport.Qdens_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Qdens_add
/--
info: 'VacuumTransport.ChrA_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ChrA_rankOne
/--
info: 'VacuumTransport.Q2_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2_rankOne
/--
info: 'VacuumTransport.Qdens_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Qdens_rankOne
/--
info: 'VacuumTransport.Qdens_rankOne_crossI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Qdens_rankOne_crossI
/--
info: 'VacuumTransport.Qdens_rankOne_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Qdens_rankOne_cross
/--
info: 'VacuumTransport.Qdens_rankOne_eq_half_Pform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Qdens_rankOne_eq_half_Pform
/--
info: 'VacuumTransport.ChrA_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ChrA_symm
/--
info: 'VacuumTransport.dChrJ_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dChrJ_symm
/--
info: 'VacuumTransport.trChr_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trChr_eq
/--
info: 'VacuumTransport.djJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.djJ_eq
/--
info: 'VacuumTransport.dInvJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dInvJ_eq
/--
info: 'VacuumTransport.sum_ChrA_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_ChrA_trace
/--
info: 'VacuumTransport.scalDensJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.scalDensJ_eq
/--
info: 'VacuumTransport.Qdens_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Qdens_eq
/--
info: 'VacuumTransport.divJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.divJ_eq
/--
info: 'VacuumTransport.palatini_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.palatini_jet
/--
info: 'VacuumTransport.detArr_toArr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.detArr_toArr
/--
info: 'VacuumTransport.differentiable_detArr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.differentiable_detArr
/--
info: 'VacuumTransport.hasDerivAt_arr_of_hasMatDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_arr_of_hasMatDeriv
/--
info: 'VacuumTransport.hasDerivAt_det_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_det_path
/--
info: 'VacuumTransport.hasMatDeriv_inv_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasMatDeriv_inv_path
/--
info: 'VacuumTransport.hasDerivAt_sqrt_abs_det_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_sqrt_abs_det_path
/--
info: 'VacuumTransport.hasDerivAt_line_of_differentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_line_of_differentiableAt
/--
info: 'VacuumTransport.pdv_eq_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pdv_eq_fderiv
/--
info: 'VacuumTransport.differentiable_pdv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.differentiable_pdv
/--
info: 'VacuumTransport.hasDerivAt_g_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_g_line
/--
info: 'VacuumTransport.hasMatDeriv_g_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasMatDeriv_g_line
/--
info: 'VacuumTransport.hasMatDeriv_dgF_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasMatDeriv_dgF_line
/--
info: 'VacuumTransport.hasMatDeriv_GF_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasMatDeriv_GF_line
/--
info: 'VacuumTransport.dInvJ_eq_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dInvJ_eq_mat
/--
info: 'VacuumTransport.hasDerivAt_ChrA_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_ChrA_path
/--
info: 'VacuumTransport.hasDerivAt_ChrF_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_ChrF_line
/--
info: 'VacuumTransport.hasDerivAt_WJ_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_WJ_line
/--
info: 'VacuumTransport.isSymm_GF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isSymm_GF
/--
info: 'VacuumTransport.isSymm_dgF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isSymm_dgF
/--
info: 'VacuumTransport.isSymm_ddgF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isSymm_ddgF
/--
info: 'VacuumTransport.hasDerivAt_jF_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_jF_line
/--
info: 'VacuumTransport.einsteinHilbert_palatini' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.einsteinHilbert_palatini
/--
info: 'VacuumTransport.inv_add_second_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.inv_add_second_order
/--
info: 'VacuumTransport.PsiUnred_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PsiUnred_eq
/--
info: 'VacuumTransport.PsiUnred_factor_R1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PsiUnred_factor_R1
/--
info: 'VacuumTransport.PsiUnred_factor_R2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PsiUnred_factor_R2
/--
info: 'VacuumTransport.PsiUnred_factor_R3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PsiUnred_factor_R3
/--
info: 'VacuumTransport.continuous_bdot_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_bdot_pair
/--
info: 'VacuumTransport.continuous_qb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_qb
/--
info: 'VacuumTransport.isOpen_region₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isOpen_region₁
/--
info: 'VacuumTransport.isOpen_region₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isOpen_region₂
/--
info: 'VacuumTransport.isOpen_region₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isOpen_region₃
/--
info: 'VacuumTransport.mem_regions_of_not_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mem_regions_of_not_diag
/--
info: 'VacuumTransport.contDiffOn_ThetaR1₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_ThetaR1₂
/--
info: 'VacuumTransport.contDiffOn_ThetaR1₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_ThetaR1₃
/--
info: 'VacuumTransport.contDiffOn_XR1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_XR1
/--
info: 'VacuumTransport.contDiffOn_ThetaR2₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_ThetaR2₂
/--
info: 'VacuumTransport.contDiffOn_ThetaR2₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_ThetaR2₃
/--
info: 'VacuumTransport.contDiffOn_ThetaR3₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_ThetaR3₁
/--
info: 'VacuumTransport.contDiffOn_ThetaR3₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_ThetaR3₂
/--
info: 'VacuumTransport.contDiffOn_ThetaR3₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_ThetaR3₃
/--
info: 'VacuumTransport.contDiffOn_XR3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_XR3
/--
info: 'VacuumTransport.isTrilinear_alphaJ₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_alphaJ₂
/--
info: 'VacuumTransport.isTrilinear_alphaJ₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_alphaJ₃
/--
info: 'VacuumTransport.isTrilinear_ThetaR1₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_ThetaR1₂
/--
info: 'VacuumTransport.isTrilinear_ThetaR1₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_ThetaR1₃
/--
info: 'VacuumTransport.isTrilinear_ThetaR2₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_ThetaR2₂
/--
info: 'VacuumTransport.isTrilinear_ThetaR2₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_ThetaR2₃
/--
info: 'VacuumTransport.isTrilinear_ThetaR3₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_ThetaR3₁
/--
info: 'VacuumTransport.isTrilinear_ThetaR3₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_ThetaR3₂
/--
info: 'VacuumTransport.isTrilinear_ThetaR3₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_ThetaR3₃
/--
info: 'VacuumTransport.offdiag_smooth_covariance_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.offdiag_smooth_covariance_ideal
/-! ### `VacuumTransport/EinsteinExpansionCubic.lean` -/

/--
info: 'VacuumTransport.Q2_eq_Q2tri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2_eq_Q2tri
/--
info: 'VacuumTransport.hasDerivAt_ChrA_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_ChrA_metric
/--
info: 'VacuumTransport.hasDerivAt_Q2_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_Q2_path
/--
info: 'VacuumTransport.ChrA_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ChrA_smul
/--
info: 'VacuumTransport.Q2tri_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2tri_add_left
/--
info: 'VacuumTransport.Q2tri_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2tri_add_right
/--
info: 'VacuumTransport.Q2tri_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2tri_smul_left
/--
info: 'VacuumTransport.Q2tri_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2tri_smul_right
/--
info: 'VacuumTransport.Qdens_eq_half_Cform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Qdens_eq_half_Cform
/--
info: 'VacuumTransport.Cform_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Cform_comm
/--
info: 'VacuumTransport.dCform_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dCform_comm
/--
info: 'VacuumTransport.hasDerivAt_Cform_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_Cform_line
/--
info: 'VacuumTransport.symM_inv_of_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symM_inv_of_symm
/--
info: 'VacuumTransport.Qpol_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Qpol_rankOne
/--
info: 'VacuumTransport.dCform_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dCform_rankOne
/--
info: 'VacuumTransport.Vcyc_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Vcyc_rankOne
/--
info: 'VacuumTransport.Vcyc_planeWave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Vcyc_planeWave
/--
info: 'VacuumTransport.firstVar_degreeTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.firstVar_degreeTwo
/--
info: 'VacuumTransport.Qdens_add_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Qdens_add_expand
/--
info: 'VacuumTransport.arrAbs_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.arrAbs_nonneg
/--
info: 'VacuumTransport.arr_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.arr_eq_sum
/--
info: 'VacuumTransport.abs_bilin_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.abs_bilin_le
/--
info: 'VacuumTransport.cRem_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cRem_add_left
/--
info: 'VacuumTransport.cRem_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cRem_add_right
/--
info: 'VacuumTransport.cRem_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cRem_smul_left
/--
info: 'VacuumTransport.cRem_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cRem_smul_right
/--
info: 'VacuumTransport.contDiff_detArr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_detArr
/--
info: 'VacuumTransport.inv_entry_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.inv_entry_eq
/--
info: 'VacuumTransport.contDiffAt_inv_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffAt_inv_entry
/--
info: 'VacuumTransport.contDiffAt_Q2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffAt_Q2
/--
info: 'VacuumTransport.contDiffAt_Cform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffAt_Cform
/--
info: 'VacuumTransport.exists_taylor2_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_taylor2_bound
/--
info: 'VacuumTransport.cRem_taylor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cRem_taylor
/--
info: 'VacuumTransport.cRem_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cRem_bound
/-! ### `VacuumTransport/EinsteinM2.lean` -/

/--
info: 'VacuumTransport.Cform_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Cform_add_left
/--
info: 'VacuumTransport.Cform_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Cform_add_right
/--
info: 'VacuumTransport.dCform_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dCform_add_left
/--
info: 'VacuumTransport.dCform_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dCform_add_right
/--
info: 'VacuumTransport.dCform_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dCform_smul_left
/--
info: 'VacuumTransport.dCform_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dCform_smul_right
/--
info: 'VacuumTransport.Q2tri_add_G0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2tri_add_G0
/--
info: 'VacuumTransport.ChrA_add_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ChrA_add_metric
/--
info: 'VacuumTransport.ChrA_smul_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ChrA_smul_metric
/--
info: 'VacuumTransport.Q2tri_add_G1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2tri_add_G1
/--
info: 'VacuumTransport.Q2tri_add_G2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2tri_add_G2
/--
info: 'VacuumTransport.Q2tri_smul_G0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2tri_smul_G0
/--
info: 'VacuumTransport.Q2tri_smul_G1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2tri_smul_G1
/--
info: 'VacuumTransport.Q2tri_smul_G2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Q2tri_smul_G2
/--
info: 'VacuumTransport.dCform_add_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dCform_add_dir
/--
info: 'VacuumTransport.dCform_smul_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dCform_smul_dir
/--
info: 'VacuumTransport.contDiffAt_Q2tri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffAt_Q2tri
/--
info: 'VacuumTransport.contDiffAt_dCform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffAt_dCform
/--
info: 'VacuumTransport.hasDerivAt_dCform_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_dCform_line
/--
info: 'VacuumTransport.dRem_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dRem_add_left
/--
info: 'VacuumTransport.dRem_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dRem_add_right
/--
info: 'VacuumTransport.dRem_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dRem_smul_left
/--
info: 'VacuumTransport.dRem_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dRem_smul_right
/--
info: 'VacuumTransport.exists_lipschitz_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_lipschitz_at_zero
/--
info: 'VacuumTransport.dRem_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dRem_bound
/--
info: 'VacuumTransport.dRem_taylor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dRem_taylor
/--
info: 'VacuumTransport.firstVar_background_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.firstVar_background_expand
/--
info: 'VacuumTransport.firstVar_background_degreeTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.firstVar_background_degreeTwo
/--
info: 'VacuumTransport.arrAbs_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.arrAbs_add_le
/--
info: 'VacuumTransport.firstVar_remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.firstVar_remainder_bound
/-! ### `VacuumTransport/FidelityRepairs.lean` -/

/--
info: 'VacuumTransport.frobI_PopL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_PopL
/--
info: 'VacuumTransport.BformI_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BformI_swap
/--
info: 'VacuumTransport.PopL_eq_sum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PopL_eq_sum_single
/--
info: 'VacuumTransport.Ccoef_eq_BformI_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ccoef_eq_BformI_transpose
/--
info: 'VacuumTransport.Ccoef_codex_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ccoef_codex_test
/--
info: 'VacuumTransport.effStress_eq_quarter_physStress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.effStress_eq_quarter_physStress
/--
info: 'VacuumTransport.neg_dqMetric_eq_physStress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.neg_dqMetric_eq_physStress
/--
info: 'VacuumTransport.stress_identity_physStress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.stress_identity_physStress
/--
info: 'VacuumTransport.stress_identity_effStress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.stress_identity_effStress
/--
info: 'VacuumTransport.physStress_dominant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.physStress_dominant
/--
info: 'VacuumTransport.physStress_dominant_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.physStress_dominant_ae
/--
info: 'VacuumTransport.physStress_dominant_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.physStress_dominant_integral
/--
info: 'VacuumTransport.qb_g_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.qb_g_add
/--
info: 'VacuumTransport.qb_g_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.qb_g_neg
/--
info: 'VacuumTransport.bdot_g_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_g_neg_left
/--
info: 'VacuumTransport.unit_pair_mem_Δ₀_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.unit_pair_mem_Δ₀_iff
/--
info: 'VacuumTransport.lemma31_geometric_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lemma31_geometric_coverage
/--
info: 'VacuumTransport.integrable_of_dom3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_of_dom3
/--
info: 'VacuumTransport.RepairedMixedData.e₁_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.RepairedMixedData.e₁_integrable
/--
info: 'VacuumTransport.RepairedMixedData.e₂_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.RepairedMixedData.e₂_integrable
/--
info: 'VacuumTransport.RepairedMixedData.e₃_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.RepairedMixedData.e₃_integrable
/--
info: 'VacuumTransport.RepairedMixedData.tendsto_B_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.RepairedMixedData.tendsto_B_sup
/--
info: 'VacuumTransport.M19_repaired_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M19_repaired_tendsto_zero
/--
info: 'VacuumTransport.norm_vanW_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_vanW_le
/--
info: 'VacuumTransport.lipschitz_vanW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lipschitz_vanW
/--
info: 'VacuumTransport.exists_repairedMixed_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_repairedMixed_witness
/--
info: 'VacuumTransport.badMix_not_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.badMix_not_integrable
/--
info: 'VacuumTransport.dyadic_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dyadic_telescope
/--
info: 'VacuumTransport.tendsto_dyadic_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_dyadic_tail
/--
info: 'VacuumTransport.dyadic_telescope_from' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dyadic_telescope_from
/--
info: 'VacuumTransport.M12_repaired_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.M12_repaired_tendsto_zero
/--
info: 'VacuumTransport.re_I_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.re_I_mul
/--
info: 'VacuumTransport.conj_fourier_of_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.conj_fourier_of_real
/--
info: 'VacuumTransport.triForm_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.triForm_conj
/--
info: 'VacuumTransport.triForm_re_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.triForm_re_eq_zero
/--
info: 'VacuumTransport.CollarCaplocData.pairingI_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.CollarCaplocData.pairingI_eq
/--
info: 'VacuumTransport.CollarCaplocData.collar_boundI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.CollarCaplocData.collar_boundI
/--
info: 'VacuumTransport.CollarCaplocData.toInputsI_Cdiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.CollarCaplocData.toInputsI_Cdiag
/--
info: 'VacuumTransport.CollarCaplocData.pairing_eq_zero_of_real_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.CollarCaplocData.pairing_eq_zero_of_real_odd
/--
info: 'VacuumTransport.ConcreteCollarData.collar_boundI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ConcreteCollarData.collar_boundI
/--
info: 'VacuumTransport.card_filter_twoPairs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.card_filter_twoPairs_le
/--
info: 'VacuumTransport.exists_twoCapCollar_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_twoCapCollar_witness
/--
info: 'VacuumTransport.ballEnergy_le_ballEnergyF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ballEnergy_le_ballEnergyF
/--
info: 'VacuumTransport.pow_mul_ballEnergyF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pow_mul_ballEnergyF
/--
info: 'VacuumTransport.sum_cellForcing_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_cellForcing_le
/--
info: 'VacuumTransport.RepairedShrinkingBall.cellForcing_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.RepairedShrinkingBall.cellForcing_ne_top
/--
info: 'VacuumTransport.RepairedShrinkingBall.cellEnergy_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.RepairedShrinkingBall.cellEnergy_ne_top
/--
info: 'VacuumTransport.RepairedShrinkingBall.forcing_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.RepairedShrinkingBall.forcing_sum_le
/--
info: 'VacuumTransport.RepairedShrinkingBall.energy_budget_forcing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.RepairedShrinkingBall.energy_budget_forcing
/--
info: 'VacuumTransport.RepairedShrinkingBall.good_ball_rescaled_repaired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.RepairedShrinkingBall.good_ball_rescaled_repaired
/--
info: 'VacuumTransport.RepairedShrinkingBall.rescaled_forcing_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.RepairedShrinkingBall.rescaled_forcing_bound
/--
info: 'VacuumTransport.RepairedShrinkingBall.rescaled_forcing_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.RepairedShrinkingBall.rescaled_forcing_le
/--
info: 'VacuumTransport.ofReal_inv_comb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ofReal_inv_comb
/--
info: 'VacuumTransport.one_le_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.one_le_ofReal
/--
info: 'VacuumTransport.riesz_thorin_measurable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.riesz_thorin_measurable
/-! ### `VacuumTransport/GeneralLorentzian/API.lean` -/

/--
info: 'VacuumTransport.bdotI_bmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_bmat
/--
info: 'VacuumTransport.contrI_bmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_bmat
/--
info: 'VacuumTransport.trbI_bmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_bmat
/--
info: 'VacuumTransport.ipbI_bmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_bmat
/--
info: 'VacuumTransport.symI_eq_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_eq_sym
/--
info: 'VacuumTransport.frobI_eq_frob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_eq_frob
/--
info: 'VacuumTransport.bdot_g_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_g_minkowski
/--
info: 'VacuumTransport.qb_g_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.qb_g_minkowski
/--
info: 'VacuumTransport.contr_g_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_g_minkowski
/--
info: 'VacuumTransport.trb_g_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_g_minkowski
/--
info: 'VacuumTransport.ipb_g_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_g_minkowski
/--
info: 'VacuumTransport.PcoreI_bmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_bmat
/--
info: 'VacuumTransport.dPcoreI_bmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_bmat
/--
info: 'VacuumTransport.Pform_g_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_g_minkowski
/--
info: 'VacuumTransport.dP_g_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_g_minkowski
/--
info: 'VacuumTransport.Pop_g_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_g_minkowski
/--
info: 'VacuumTransport.Ric_g_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ric_g_minkowski
/--
info: 'VacuumTransport.ChrI_bmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ChrI_bmat
/--
info: 'VacuumTransport.ggDensity_g_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ggDensity_g_minkowski
/--
info: 'VacuumTransport.isSymmM_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isSymmM_congr
/--
info: 'VacuumTransport.pullback_inv'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pullback_inv'
/--
info: 'VacuumTransport.bdot_g_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_g_pullback
/--
info: 'VacuumTransport.qb_g_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.qb_g_pullback
/--
info: 'VacuumTransport.contr_g_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_g_pullback
/--
info: 'VacuumTransport.trb_g_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_g_pullback
/--
info: 'VacuumTransport.ipb_g_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_g_pullback
/--
info: 'VacuumTransport.Pform_g_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_g_pullback
/--
info: 'VacuumTransport.Bform_g_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Bform_g_pullback
/--
info: 'VacuumTransport.dP_g_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_g_pullback
/--
info: 'VacuumTransport.Pop_g_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_g_pullback
/--
info: 'VacuumTransport.ggDensity_g_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ggDensity_g_pullback
/--
info: 'VacuumTransport.gammaGamma_polarization_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.gammaGamma_polarization_g
/--
info: 'VacuumTransport.gammaGamma_polarization_two_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.gammaGamma_polarization_two_g
/--
info: 'VacuumTransport.inv_mat_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.inv_mat_inv
/--
info: 'VacuumTransport.hessian_eq_neg_raise_trRev_ricci_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hessian_eq_neg_raise_trRev_ricci_g
/--
info: 'VacuumTransport.kernel_offcone_iff_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kernel_offcone_iff_g
/-! ### `VacuumTransport/GeneralLorentzian/Algebra.lean` -/

/--
info: 'VacuumTransport.sum_block_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_block_swap
/--
info: 'VacuumTransport.bdotI_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_eq
/--
info: 'VacuumTransport.contrI_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_eq
/--
info: 'VacuumTransport.trbI_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_eq
/--
info: 'VacuumTransport.frobI_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_comm
/--
info: 'VacuumTransport.frobI_eq_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_eq_trace
/--
info: 'VacuumTransport.ipbI_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_eq
/--
info: 'VacuumTransport.bdotI_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_add_left
/--
info: 'VacuumTransport.bdotI_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_add_right
/--
info: 'VacuumTransport.bdotI_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_sub_left
/--
info: 'VacuumTransport.bdotI_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_sub_right
/--
info: 'VacuumTransport.bdotI_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_smul_left
/--
info: 'VacuumTransport.bdotI_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_smul_right
/--
info: 'VacuumTransport.bdotI_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_neg_left
/--
info: 'VacuumTransport.bdotI_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_neg_right
/--
info: 'VacuumTransport.bdotI_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_zero_left
/--
info: 'VacuumTransport.bdotI_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_zero_right
/--
info: 'VacuumTransport.bdotI_addG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_addG
/--
info: 'VacuumTransport.bdotI_negG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_negG
/--
info: 'VacuumTransport.bdotI_smulG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_smulG
/--
info: 'VacuumTransport.contrI_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_add_left
/--
info: 'VacuumTransport.contrI_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_sub_left
/--
info: 'VacuumTransport.contrI_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_smul_left
/--
info: 'VacuumTransport.contrI_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_neg_left
/--
info: 'VacuumTransport.contrI_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_zero_left
/--
info: 'VacuumTransport.contrI_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_add_right
/--
info: 'VacuumTransport.contrI_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_sub_right
/--
info: 'VacuumTransport.contrI_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_smul_right
/--
info: 'VacuumTransport.contrI_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_neg_right
/--
info: 'VacuumTransport.contrI_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_zero_right
/--
info: 'VacuumTransport.contrI_addG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_addG
/--
info: 'VacuumTransport.contrI_negG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_negG
/--
info: 'VacuumTransport.trbI_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_add
/--
info: 'VacuumTransport.trbI_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_sub
/--
info: 'VacuumTransport.trbI_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_smul
/--
info: 'VacuumTransport.trbI_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_neg
/--
info: 'VacuumTransport.trbI_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_zero
/--
info: 'VacuumTransport.trbI_addG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_addG
/--
info: 'VacuumTransport.trbI_negG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_negG
/--
info: 'VacuumTransport.ipbI_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_add_left
/--
info: 'VacuumTransport.ipbI_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_sub_left
/--
info: 'VacuumTransport.ipbI_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_smul_left
/--
info: 'VacuumTransport.ipbI_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_neg_left
/--
info: 'VacuumTransport.ipbI_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_add_right
/--
info: 'VacuumTransport.ipbI_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_sub_right
/--
info: 'VacuumTransport.ipbI_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_smul_right
/--
info: 'VacuumTransport.ipbI_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_neg_right
/--
info: 'VacuumTransport.ipbI_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_zero_left
/--
info: 'VacuumTransport.ipbI_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_zero_right
/--
info: 'VacuumTransport.symI_add_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_add_left
/--
info: 'VacuumTransport.symI_add_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_add_right
/--
info: 'VacuumTransport.symI_sub_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_sub_left
/--
info: 'VacuumTransport.symI_sub_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_sub_right
/--
info: 'VacuumTransport.symI_smul_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_smul_left
/--
info: 'VacuumTransport.symI_smul_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_smul_right
/--
info: 'VacuumTransport.symI_neg_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_neg_left
/--
info: 'VacuumTransport.symI_neg_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_neg_right
/--
info: 'VacuumTransport.symI_zero_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_zero_left
/--
info: 'VacuumTransport.symI_zero_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_zero_right
/--
info: 'VacuumTransport.symI_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_comm
/--
info: 'VacuumTransport.symI_symM' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_symM
/--
info: 'VacuumTransport.frobI_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_add_left
/--
info: 'VacuumTransport.frobI_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_smul_left
/--
info: 'VacuumTransport.frobI_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_add_right
/--
info: 'VacuumTransport.frobI_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_smul_right
/--
info: 'VacuumTransport.frobI_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_sub_right
/--
info: 'VacuumTransport.frobI_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_sub_left
/--
info: 'VacuumTransport.frobI_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_neg_right
/--
info: 'VacuumTransport.frobI_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_zero_right
/--
info: 'VacuumTransport.SymM.add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SymM.add
/--
info: 'VacuumTransport.SymM.sub' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SymM.sub
/--
info: 'VacuumTransport.SymM.smul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SymM.smul
/--
info: 'VacuumTransport.SymM.neg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SymM.neg
/--
info: 'VacuumTransport.SymM.transpose_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SymM.transpose_eq
/--
info: 'VacuumTransport.bdotI_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_comm
/--
info: 'VacuumTransport.contrI_symI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_symI
/--
info: 'VacuumTransport.trbI_symI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_symI
/--
info: 'VacuumTransport.contrI_eq_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_eq_mulVec
/--
info: 'VacuumTransport.bdotI_contrI_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_contrI_swap
/--
info: 'VacuumTransport.ipbI_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_comm
/--
info: 'VacuumTransport.bdotI_contrI_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_contrI_eq
/--
info: 'VacuumTransport.dotProduct_mulVec_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dotProduct_mulVec_symm
/--
info: 'VacuumTransport.frobI_symI_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_symI_left
/--
info: 'VacuumTransport.SymM.mul_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.SymM.mul_mul_transpose
/--
info: 'VacuumTransport.ipbI_symI_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_symI_left
/--
info: 'VacuumTransport.ipbI_symI_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_symI_right
/--
info: 'VacuumTransport.bdotI_mulG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_mulG
/--
info: 'VacuumTransport.contrI_mulG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_mulG
/--
info: 'VacuumTransport.trbI_mulG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_mulG
/-! ### `VacuumTransport/GeneralLorentzian/Covariance.lean` -/

/--
info: 'VacuumTransport.isUnit_det_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isUnit_det_transpose
/--
info: 'VacuumTransport.cancel_left₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cancel_left₁
/--
info: 'VacuumTransport.cancel_left₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cancel_left₂
/--
info: 'VacuumTransport.cancel_left₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cancel_left₃
/--
info: 'VacuumTransport.cancel_left₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cancel_left₄
/--
info: 'VacuumTransport.pull_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pull_mulVec
/--
info: 'VacuumTransport.bdotI_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_cov
/--
info: 'VacuumTransport.contrI_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_cov
/--
info: 'VacuumTransport.trbI_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_cov
/--
info: 'VacuumTransport.ipbI_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_cov
/--
info: 'VacuumTransport.qbI_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.qbI_cov
/--
info: 'VacuumTransport.BcoreI_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BcoreI_cov
/--
info: 'VacuumTransport.PcoreI_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_cov
/--
info: 'VacuumTransport.dPcoreI_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_cov
/--
info: 'VacuumTransport.symI_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_cov
/--
info: 'VacuumTransport.vecMulVec_inv_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vecMulVec_inv_cov
/--
info: 'VacuumTransport.PopI_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PopI_cov
/-! ### `VacuumTransport/GeneralLorentzian/Ideal.lean` -/

/--
info: 'VacuumTransport.lvecI_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvecI_skew
/--
info: 'VacuumTransport.lvecI_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvecI_self
/--
info: 'VacuumTransport.lvarI_symM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvarI_symM
/--
info: 'VacuumTransport.contrI_lvarI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_lvarI
/--
info: 'VacuumTransport.trbI_lvarI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_lvarI
/--
info: 'VacuumTransport.ipbI_lvarI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_lvarI
/--
info: 'VacuumTransport.lorentz_invarianceI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lorentz_invarianceI
/--
info: 'VacuumTransport.lorentz_identityI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lorentz_identityI
/--
info: 'VacuumTransport.lvar_g_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvar_g_isSymm
/--
info: 'VacuumTransport.lorentz_invariance_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lorentz_invariance_g
/--
info: 'VacuumTransport.lorentz_identity_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lorentz_identity_g
/--
info: 'VacuumTransport.contr_g_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_g_add_left
/--
info: 'VacuumTransport.contr_g_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_g_smul_left
/--
info: 'VacuumTransport.dP_g_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_g_add_left
/--
info: 'VacuumTransport.dP_g_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_g_add_right
/--
info: 'VacuumTransport.dP_g_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_g_smul_left
/--
info: 'VacuumTransport.dP_g_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_g_smul_right
/--
info: 'VacuumTransport.dP_g_add_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_g_add_dir
/--
info: 'VacuumTransport.dP_g_smul_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_g_smul_dir
/--
info: 'VacuumTransport.lvar_g_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvar_g_add_left
/--
info: 'VacuumTransport.lvar_g_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvar_g_smul_left
/--
info: 'VacuumTransport.lvar_g_add_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvar_g_add_U
/--
info: 'VacuumTransport.lvar_g_smul_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lvar_g_smul_U
/--
info: 'VacuumTransport.Yof_g_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Yof_g_add
/--
info: 'VacuumTransport.Yof_g_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Yof_g_smul
/--
info: 'VacuumTransport.Phi_g_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Phi_g_add
/--
info: 'VacuumTransport.Phi_g_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Phi_g_smul
/--
info: 'VacuumTransport.decomp_offcone_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.decomp_offcone_g
/--
info: 'VacuumTransport.PsiRed_g_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PsiRed_g_minkowski
/--
info: 'VacuumTransport.IsTrilinear.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsTrilinear.add
/--
info: 'VacuumTransport.J₂_g.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.J₂_g.add
/--
info: 'VacuumTransport.J₃_g.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.J₃_g.add
/--
info: 'VacuumTransport.InIdeal_g.add_J₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.InIdeal_g.add_J₂
/--
info: 'VacuumTransport.InIdeal_g.add_J₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.InIdeal_g.add_J₃
/--
info: 'VacuumTransport.InIdeal_g.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.InIdeal_g.congr
/--
info: 'VacuumTransport.isTrilinear_frob_lvar_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_frob_lvar_g
/--
info: 'VacuumTransport.isTrilinear_swap₂₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_swap₂₃
/--
info: 'VacuumTransport.contr_g_add_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_g_add_n
/--
info: 'VacuumTransport.contr_g_smul_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contr_g_smul_n
/--
info: 'VacuumTransport.isTrilinear_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTrilinear_zero
/--
info: 'VacuumTransport.psi_mem_ideal_of_bdot_ne_zero_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.psi_mem_ideal_of_bdot_ne_zero_g
/--
info: 'VacuumTransport.psi_mem_ideal_of_qn_ne_zero_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.psi_mem_ideal_of_qn_ne_zero_g
/--
info: 'VacuumTransport.psi_mem_ideal_of_qe_ne_zero_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.psi_mem_ideal_of_qe_ne_zero_g
/--
info: 'VacuumTransport.psi_mem_ideal_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.psi_mem_ideal_g
/--
info: 'VacuumTransport.pairing_vanishes_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pairing_vanishes_g
/-! ### `VacuumTransport/GeneralLorentzian/Metric.lean` -/

/--
info: 'VacuumTransport.bmat_eq_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bmat_eq_diagonal
/--
info: 'VacuumTransport.bmat_mul_bmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bmat_mul_bmat
/--
info: 'VacuumTransport.bmat_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bmat_transpose
/--
info: 'VacuumTransport.det_bmat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.det_bmat
/--
info: 'VacuumTransport.bmat_symM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bmat_symM
/--
info: 'VacuumTransport.LorentzMetric.inv_symM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.inv_symM
/--
info: 'VacuumTransport.LorentzMetric.mat_symM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.mat_symM
/--
info: 'VacuumTransport.LorentzMetric.isUnit_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.isUnit_frame
/--
info: 'VacuumTransport.LorentzMetric.ext_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.ext_frame
/--
info: 'VacuumTransport.LorentzMetric.pullback_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.pullback_frame
/--
info: 'VacuumTransport.LorentzMetric.pullback_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.pullback_mat
/--
info: 'VacuumTransport.LorentzMetric.pullback_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.pullback_inv
/--
info: 'VacuumTransport.LorentzMetric.jb_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.jb_pos
/--
info: 'VacuumTransport.LorentzMetric.jb_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.jb_ne_zero
/--
info: 'VacuumTransport.LorentzMetric.det_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.det_mat
/--
info: 'VacuumTransport.LorentzMetric.det_mat_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.det_mat_neg
/--
info: 'VacuumTransport.LorentzMetric.jb_eq_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.jb_eq_sqrt
/--
info: 'VacuumTransport.LorentzMetric.pullback_jb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.pullback_jb
/--
info: 'VacuumTransport.LorentzMetric.trbI_inv_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.trbI_inv_mat
/--
info: 'VacuumTransport.minkowskiMetric_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.minkowskiMetric_mat
/--
info: 'VacuumTransport.minkowskiMetric_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.minkowskiMetric_inv
/--
info: 'VacuumTransport.minkowskiMetric_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.minkowskiMetric_frame
/--
info: 'VacuumTransport.jb_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.jb_minkowski
/--
info: 'VacuumTransport.eq_minkowski_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eq_minkowski_pullback
/--
info: 'VacuumTransport.LorentzMetric.det_frame_inv_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.LorentzMetric.det_frame_inv_ne_zero
/--
info: 'VacuumTransport.pullback_frame_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pullback_frame_inv
/--
info: 'VacuumTransport.shearFrame_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.shearFrame_upper
/--
info: 'VacuumTransport.det_shearFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.det_shearFrame
/--
info: 'VacuumTransport.shearFrame_col0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.shearFrame_col0
/--
info: 'VacuumTransport.shearFrame_00' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.shearFrame_00
/--
info: 'VacuumTransport.shearFrame_01' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.shearFrame_01
/--
info: 'VacuumTransport.shearMetric_01' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.shearMetric_01
/--
info: 'VacuumTransport.exists_nondiagonal_lorentzMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_nondiagonal_lorentzMetric
/-! ### `VacuumTransport/GeneralLorentzian/MetricDerivative.lean` -/

/--
info: 'VacuumTransport.hasDerivAt_det_one_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_det_one_add_smul
/--
info: 'VacuumTransport.hasDerivAt_det_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_det_line
/--
info: 'VacuumTransport.hasMatDeriv_inv_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasMatDeriv_inv_line
/--
info: 'VacuumTransport.trace_mul_eq_trbI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trace_mul_eq_trbI
/--
info: 'VacuumTransport.mat_inv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mat_inv_eq
/--
info: 'VacuumTransport.jb_eq_sqrt_neg_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.jb_eq_sqrt_neg_det
/--
info: 'VacuumTransport.hasDerivAt_jb_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_jb_line
/--
info: 'VacuumTransport.metricPform_mat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.metricPform_mat
/--
info: 'VacuumTransport.hasDerivAt_metricPform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_metricPform
/--
info: 'VacuumTransport.hasDerivAt_metric_qb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_metric_qb
/--
info: 'VacuumTransport.symVar_g_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symVar_g_isSymm
/--
info: 'VacuumTransport.cov1_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cov1_g
/--
info: 'VacuumTransport.Pform_g_eq_frob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pform_g_eq_frob
/--
info: 'VacuumTransport.dMetricP_g_null_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dMetricP_g_null_kernel
/--
info: 'VacuumTransport.symVar_g_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symVar_g_add_left
/--
info: 'VacuumTransport.symVar_g_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symVar_g_smul_left
/--
info: 'VacuumTransport.symVar_g_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symVar_g_add_right
/--
info: 'VacuumTransport.symVar_g_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symVar_g_smul_right
/--
info: 'VacuumTransport.trb_g_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_g_add
/--
info: 'VacuumTransport.trb_g_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trb_g_smul
/--
info: 'VacuumTransport.offdiag_unreduced_mem_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.offdiag_unreduced_mem_ideal
/-! ### `VacuumTransport/GeneralLorentzian/Null.lean` -/

/--
info: 'VacuumTransport.vecMul_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vecMul_sym
/--
info: 'VacuumTransport.Ucirc_g_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ucirc_g_row
/--
info: 'VacuumTransport.Ucirc_g_isSymm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ucirc_g_isSymm
/--
info: 'VacuumTransport.Ucirc_g_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ucirc_g_col
/--
info: 'VacuumTransport.Ucirc_g_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ucirc_g_decomp
/--
info: 'VacuumTransport.PopI_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PopI_sub
/--
info: 'VacuumTransport.Pop_g_Ucirc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pop_g_Ucirc
/--
info: 'VacuumTransport.Ucirc_g_transverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ucirc_g_transverse
/--
info: 'VacuumTransport.PcoreI_eq_zero_of_Pop_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_eq_zero_of_Pop_g
/--
info: 'VacuumTransport.dP_g_null_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dP_g_null_kernel
/--
info: 'VacuumTransport.screen_ip_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.screen_ip_indep
/--
info: 'VacuumTransport.dotProduct_bmat_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dotProduct_bmat_mulVec
/--
info: 'VacuumTransport.frame_transpose_inv_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frame_transpose_inv_mulVec
/--
info: 'VacuumTransport.frame_inv_transpose_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frame_inv_transpose_mulVec
/--
info: 'VacuumTransport.bdot_g_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdot_g_frame
/--
info: 'VacuumTransport.qb_g_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.qb_g_frame
/--
info: 'VacuumTransport.ipb_g_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb_g_frame
/--
info: 'VacuumTransport.isTimelike_iff_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTimelike_iff_frame
/--
info: 'VacuumTransport.pairing_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pairing_frame
/--
info: 'VacuumTransport.minkowski_pairing_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.minkowski_pairing_ne_zero
/--
info: 'VacuumTransport.pairing_ne_zero_of_null_timelike' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pairing_ne_zero_of_null_timelike
/--
info: 'VacuumTransport.frame_mulVec_frameTime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frame_mulVec_frameTime
/--
info: 'VacuumTransport.inv_inv_frame_mulVec_frameTime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.inv_inv_frame_mulVec_frameTime
/--
info: 'VacuumTransport.isTimelike_frameTime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isTimelike_frameTime
/--
info: 'VacuumTransport.dotProduct_frameTime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dotProduct_frameTime
/--
info: 'VacuumTransport.Vg_g_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Vg_g_cov
/--
info: 'VacuumTransport.Ucirc_g_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ucirc_g_cov
/--
info: 'VacuumTransport.gauge_iff_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.gauge_iff_cov
/--
info: 'VacuumTransport.Ucirc_g_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Ucirc_g_single
/--
info: 'VacuumTransport.screen_ip_frameTime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.screen_ip_frameTime
/--
info: 'VacuumTransport.screen_norm_frameTime_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.screen_norm_frameTime_nonneg
/--
info: 'VacuumTransport.screen_norm_frameTime_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.screen_norm_frameTime_eq_zero_iff
/--
info: 'VacuumTransport.screen_norm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.screen_norm_nonneg
/--
info: 'VacuumTransport.screen_norm_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.screen_norm_eq_zero_iff
/--
info: 'VacuumTransport.screen_ip_indep_timelike' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.screen_ip_indep_timelike
/--
info: 'VacuumTransport.null_triangle_collinear_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.null_triangle_collinear_g
/--
info: 'VacuumTransport.projected_ricci_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.projected_ricci_g
/--
info: 'VacuumTransport.projected_ricci_euclid_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.projected_ricci_euclid_g
/--
info: 'VacuumTransport.q_R_eq_QL_Pop_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.q_R_eq_QL_Pop_g
/--
info: 'VacuumTransport.tendsto_q_R_of_tendsto_Pop_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_q_R_of_tendsto_Pop_g
/-! ### `VacuumTransport/GeneralLorentzian/PathDeriv.lean` -/

/--
info: 'VacuumTransport.hasMatDeriv_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasMatDeriv_const
/--
info: 'VacuumTransport.hasVecDeriv_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasVecDeriv_const
/--
info: 'VacuumTransport.hasMatDeriv_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasMatDeriv_line
/--
info: 'VacuumTransport.HasMatDeriv.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.HasMatDeriv.mul
/--
info: 'VacuumTransport.HasMatDeriv.transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.HasMatDeriv.transpose
/--
info: 'VacuumTransport.HasMatDeriv.mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.HasMatDeriv.mulVec
/--
info: 'VacuumTransport.hasDerivAt_bdotI_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_bdotI_path
/--
info: 'VacuumTransport.hasVecDeriv_contrI_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasVecDeriv_contrI_path
/--
info: 'VacuumTransport.hasDerivAt_trbI_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_trbI_path
/--
info: 'VacuumTransport.hasDerivAt_ipbI_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_ipbI_path
/--
info: 'VacuumTransport.hasDerivAt_PcoreI_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasDerivAt_PcoreI_path
/--
info: 'VacuumTransport.bdotI_zeroG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_zeroG
/--
info: 'VacuumTransport.contrI_zeroG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_zeroG
/--
info: 'VacuumTransport.trbI_zeroG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_zeroG
/--
info: 'VacuumTransport.ipb2I_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb2I_zero_left
/--
info: 'VacuumTransport.ipb2I_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipb2I_zero_right
/--
info: 'VacuumTransport.PcoreD_zeroG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreD_zeroG
/--
info: 'VacuumTransport.bdotI_congrN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_congrN
/--
info: 'VacuumTransport.contrI_congrN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_congrN
/--
info: 'VacuumTransport.trbI_congrN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_congrN
/--
info: 'VacuumTransport.ipbI_congrN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ipbI_congrN
/--
info: 'VacuumTransport.PcoreI_congrN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_congrN
/--
info: 'VacuumTransport.gl_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.gl_identity
/-! ### `VacuumTransport/GeneralLorentzian/Polarization.lean` -/

/--
info: 'VacuumTransport.sum3_cab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum3_cab
/--
info: 'VacuumTransport.sum4_cdba' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum4_cdba
/--
info: 'VacuumTransport.sum4_bcda' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum4_bcda
/--
info: 'VacuumTransport.sum4_dcab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum4_dcab
/--
info: 'VacuumTransport.sum4_cabd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum4_cabd
/--
info: 'VacuumTransport.sum4_dacb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum4_dacb
/--
info: 'VacuumTransport.sum4_adcb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum4_adcb
/--
info: 'VacuumTransport.sum4_adbc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum4_adbc
/--
info: 'VacuumTransport.polTerm1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.polTerm1
/--
info: 'VacuumTransport.polTerm2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.polTerm2
/--
info: 'VacuumTransport.polTerm3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.polTerm3
/--
info: 'VacuumTransport.polTerm4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.polTerm4
/--
info: 'VacuumTransport.polTerm5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.polTerm5
/--
info: 'VacuumTransport.polTerm6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.polTerm6
/--
info: 'VacuumTransport.polTerm7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.polTerm7
/--
info: 'VacuumTransport.polTerm8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.polTerm8
/--
info: 'VacuumTransport.polTerm9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.polTerm9
/--
info: 'VacuumTransport.ChrI_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ChrI_eq
/--
info: 'VacuumTransport.ChrI_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ChrI_trace
/--
info: 'VacuumTransport.ChrI_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ChrI_contract
/--
info: 'VacuumTransport.vecMul_symM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vecMul_symM
/--
info: 'VacuumTransport.mulVec_dot_symM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mulVec_dot_symM
/--
info: 'VacuumTransport.F1I_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.F1I_eq
/--
info: 'VacuumTransport.F2I_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.F2I_eq
/--
info: 'VacuumTransport.ggPolI_eq_BformI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ggPolI_eq_BformI
/--
info: 'VacuumTransport.ggDensityI_eq_half_PformI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ggDensityI_eq_half_PformI
/--
info: 'VacuumTransport.ggPolI_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ggPolI_diag
/-! ### `VacuumTransport/GeneralLorentzian/Symbol.lean` -/

/--
info: 'VacuumTransport.BcoreI_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BcoreI_diag
/--
info: 'VacuumTransport.BformI_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BformI_diag
/--
info: 'VacuumTransport.BcoreI_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BcoreI_symm
/--
info: 'VacuumTransport.BformI_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.BformI_symm
/--
info: 'VacuumTransport.PcoreI_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_symm
/--
info: 'VacuumTransport.PformI_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PformI_symm
/--
info: 'VacuumTransport.dPcoreI_eq_BcoreI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_eq_BcoreI
/--
info: 'VacuumTransport.dPcoreI_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_self
/--
info: 'VacuumTransport.PcoreI_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_line
/--
info: 'VacuumTransport.dPcoreI_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_comm
/--
info: 'VacuumTransport.dPcoreI_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_symm
/--
info: 'VacuumTransport.PcoreI_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_add_left
/--
info: 'VacuumTransport.PcoreI_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_add_right
/--
info: 'VacuumTransport.PcoreI_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_smul_left
/--
info: 'VacuumTransport.PcoreI_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_smul_right
/--
info: 'VacuumTransport.PcoreI_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_sub_left
/--
info: 'VacuumTransport.PcoreI_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_sub_right
/--
info: 'VacuumTransport.dPcoreI_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_add_left
/--
info: 'VacuumTransport.dPcoreI_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_add_right
/--
info: 'VacuumTransport.dPcoreI_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_smul_left
/--
info: 'VacuumTransport.dPcoreI_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_smul_right
/--
info: 'VacuumTransport.dPcoreI_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_sub_left
/--
info: 'VacuumTransport.dPcoreI_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_sub_right
/--
info: 'VacuumTransport.dPcoreI_add_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_add_dir
/--
info: 'VacuumTransport.dPcoreI_sub_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_sub_dir
/--
info: 'VacuumTransport.dPcoreI_smul_dir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_smul_dir
/--
info: 'VacuumTransport.symI_eq_vecMulVec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symI_eq_vecMulVec
/--
info: 'VacuumTransport.frobI_vecMulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_vecMulVec
/--
info: 'VacuumTransport.mul_vecMulVec_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mul_vecMulVec_mul
/--
info: 'VacuumTransport.contrI_eq_mulVec'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contrI_eq_mulVec'
/--
info: 'VacuumTransport.bdotI_eq_raised' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bdotI_eq_raised
/--
info: 'VacuumTransport.frobI_PopI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.frobI_PopI
/--
info: 'VacuumTransport.PopI_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PopI_gauge
/--
info: 'VacuumTransport.PformI_gauge_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PformI_gauge_left
/--
info: 'VacuumTransport.PformI_gauge_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PformI_gauge_right
/--
info: 'VacuumTransport.PcoreI_gauge_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PcoreI_gauge_left
/--
info: 'VacuumTransport.dPcoreI_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dPcoreI_gauge
/--
info: 'VacuumTransport.two_RicI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.two_RicI
/--
info: 'VacuumTransport.trbI_vecMulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_vecMulVec
/--
info: 'VacuumTransport.trbI_RicI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trbI_RicI
/--
info: 'VacuumTransport.PopI_eq_neg_raise_trRev_RicI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PopI_eq_neg_raise_trRev_RicI
/--
info: 'VacuumTransport.trRevInvI_trRevI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trRevInvI_trRevI
/--
info: 'VacuumTransport.trRevI_trRevInvI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trRevI_trRevInvI
/--
info: 'VacuumTransport.lowerI_raiseI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lowerI_raiseI
/--
info: 'VacuumTransport.lowerI_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lowerI_smul
/--
info: 'VacuumTransport.trRevInvI_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.trRevInvI_smul
/--
info: 'VacuumTransport.RicI_eq_neg_trRevInv_lower_PopI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.RicI_eq_neg_trRevInv_lower_PopI
/--
info: 'VacuumTransport.PopI_eq_zero_iff_RicI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.PopI_eq_zero_iff_RicI
/--
info: 'VacuumTransport.decomp_offconeI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.decomp_offconeI
/--
info: 'VacuumTransport.kernel_offcone_iffI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kernel_offcone_iffI
/-! ### `VacuumTransport/HarmonicAnalysis/BonyCommutatorComplete.lean` -/

/--
info: 'VacuumTransport.Lp'_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Lp'_mono
/--
info: 'VacuumTransport.Lp'_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Lp'_const_mul
/--
info: 'VacuumTransport.Lp'_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Lp'_add
/--
info: 'VacuumTransport.Lp'_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Lp'_sum
/--
info: 'VacuumTransport.Lp'_holder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Lp'_holder
/--
info: 'VacuumTransport.eLpNorm_eq_Lp'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_eq_Lp'
/--
info: 'VacuumTransport.Lp'_le_eLpNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Lp'_le_eLpNorm
/--
info: 'VacuumTransport.eLpNorm_le_Lp'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_le_Lp'
/--
info: 'VacuumTransport.Lp'_hlMaximal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Lp'_hlMaximal_le
/--
info: 'VacuumTransport.Lp'_sqE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Lp'_sqE
/--
info: 'VacuumTransport.aemeasurable_sqE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aemeasurable_sqE
/--
info: 'VacuumTransport.sqE_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sqE_mono
/--
info: 'VacuumTransport.sqE_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sqE_const_mul
/--
info: 'VacuumTransport.sqE_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sqE_add_le
/--
info: 'VacuumTransport.enorm_sum_mul_le_sqE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_sum_mul_le_sqE
/--
info: 'VacuumTransport.vec_Lp'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.vec_Lp'
/--
info: 'VacuumTransport.sq_Lp'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sq_Lp'
/--
info: 'VacuumTransport.converse_Lp'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.converse_Lp'
/--
info: 'VacuumTransport.smul2_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smul2_apply
/--
info: 'VacuumTransport.smul2_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smul2_sum_right
/--
info: 'VacuumTransport.smul2_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smul2_sum_left
/--
info: 'VacuumTransport.smul2_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smul2_add_left
/--
info: 'VacuumTransport.smul2_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.smul2_sub_right
/--
info: 'VacuumTransport.bc_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bc_sum_right
/--
info: 'VacuumTransport.bc_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bc_sum_left
/--
info: 'VacuumTransport.bc_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bc_add_left
/--
info: 'VacuumTransport.FAnn.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn.mono
/--
info: 'VacuumTransport.FBall.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FBall.mono
/--
info: 'VacuumTransport.FAnn.toFBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn.toFBall
/--
info: 'VacuumTransport.FAnn.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn.sub
/--
info: 'VacuumTransport.FBall.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FBall.sum
/--
info: 'VacuumTransport.lpPsiC_ne_zero_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lpPsiC_ne_zero_bounds
/--
info: 'VacuumTransport.bumpC_ne_zero_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bumpC_ne_zero_bound
/--
info: 'VacuumTransport.norm_dil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_dil
/--
info: 'VacuumTransport.Pj_fourier_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pj_fourier_bounds
/--
info: 'VacuumTransport.FAnn_Pj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn_Pj
/--
info: 'VacuumTransport.FBall_Sj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FBall_Sj
/--
info: 'VacuumTransport.Sj_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Sj_eq_self
/--
info: 'VacuumTransport.Sj_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Sj_eq_zero
/--
info: 'VacuumTransport.Pj_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.Pj_eq_zero
/--
info: 'VacuumTransport.sum_Pj_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_Pj_eq_self
/--
info: 'VacuumTransport.dj_Pj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dj_Pj
/--
info: 'VacuumTransport.dj_Sj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dj_Sj
/--
info: 'VacuumTransport.fourier_coe_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_coe_smul
/--
info: 'VacuumTransport.norm_clm_le_sum_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_clm_le_sum_coord
/--
info: 'VacuumTransport.dtilC_eq_dtR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dtilC_eq_dtR
/--
info: 'VacuumTransport.dtilC_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dtilC_vanish
/--
info: 'VacuumTransport.dtR_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dtR_vanish
/--
info: 'VacuumTransport.dtR_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dtR_support
/--
info: 'VacuumTransport.dtilC_dil_vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dtilC_dil_vanish
/--
info: 'VacuumTransport.two_zpow_div_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.two_zpow_div_pos
/--
info: 'VacuumTransport.opA_eq_AS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.opA_eq_AS
/--
info: 'VacuumTransport.AS_eq_kconv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.AS_eq_kconv
/--
info: 'VacuumTransport.AS_kernel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.AS_kernel_bound
/--
info: 'VacuumTransport.AS_enorm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.AS_enorm_le
/--
info: 'VacuumTransport.contDiffOn_rhoFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_rhoFactor
/--
info: 'VacuumTransport.isCS_rhoC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isCS_rhoC
/--
info: 'VacuumTransport.annular_of_lpPsiC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.annular_of_lpPsiC
/--
info: 'VacuumTransport.rhoC_annular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.rhoC_annular
/--
info: 'VacuumTransport.sum_rhoC_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_rhoC_mul
/--
info: 'VacuumTransport.zpow_smul_Pj_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.zpow_smul_Pj_eq_sum
/--
info: 'VacuumTransport.isCS_chiD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isCS_chiD
/--
info: 'VacuumTransport.chiD_annular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.chiD_annular
/--
info: 'VacuumTransport.dj_Pj_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dj_Pj_eq
/--
info: 'VacuumTransport.isCS_chiA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.isCS_chiA
/--
info: 'VacuumTransport.chiA_annular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.chiA_annular
/--
info: 'VacuumTransport.opA_Pj_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.opA_Pj_eq
/--
info: 'VacuumTransport.bc_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bc_decomp
/--
info: 'VacuumTransport.FAnn.mul_FBall'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn.mul_FBall'
/--
info: 'VacuumTransport.two_zpow_add'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.two_zpow_add'
/--
info: 'VacuumTransport.FAnn_mul_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn_mul_band
/--
info: 'VacuumTransport.FAnn_mul_band'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn_mul_band'
/--
info: 'VacuumTransport.FBall_Sj_sub3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FBall_Sj_sub3
/--
info: 'VacuumTransport.FAnn_Pj_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn_Pj_band
/--
info: 'VacuumTransport.bc_eq_termI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bc_eq_termI
/--
info: 'VacuumTransport.FAnn_termI' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn_termI
/--
info: 'VacuumTransport.bc_eq_termII' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bc_eq_termII
/--
info: 'VacuumTransport.FAnn_termII' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn_termII
/--
info: 'VacuumTransport.sqE_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sqE_mul_left
/--
info: 'VacuumTransport.sqE_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sqE_sum_le
/--
info: 'VacuumTransport.sqE_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sqE_shift
/--
info: 'VacuumTransport.integrable_schwartz_kernel_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_schwartz_kernel_mul
/--
info: 'VacuumTransport.segment_norm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.segment_norm_sub_le
/--
info: 'VacuumTransport.enorm_sub_le_of_dj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_sub_le_of_dj
/--
info: 'VacuumTransport.kernel_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kernel_moment_le
/--
info: 'VacuumTransport.termI_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.termI_pointwise
/--
info: 'VacuumTransport.termI_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.termI_Lp
/--
info: 'VacuumTransport.convMaj_mono_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.convMaj_mono_right
/--
info: 'VacuumTransport.convMaj_phiRad_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.convMaj_phiRad_mul
/--
info: 'VacuumTransport.enorm_Sj_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_Sj_le
/--
info: 'VacuumTransport.sqE_zpow_Pj_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sqE_zpow_Pj_Lp
/--
info: 'VacuumTransport.termII_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.termII_pointwise
/--
info: 'VacuumTransport.termII_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.termII_Lp
/--
info: 'VacuumTransport.dj_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dj_sum
/--
info: 'VacuumTransport.enorm_ofReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_ofReal_mul
/--
info: 'VacuumTransport.diag_piece_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.diag_piece_Lp
/--
info: 'VacuumTransport.termIII_Lp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.termIII_Lp
/--
info: 'VacuumTransport.bc_eq_terms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bc_eq_terms
/--
info: 'VacuumTransport.bony_commutator_M7_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bony_commutator_M7_dyadic
/--
info: 'VacuumTransport.exists_dyadic_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_dyadic_band
/--
info: 'VacuumTransport.bony_commutator_M7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bony_commutator_M7
/--
info: 'VacuumTransport.norm_bumpC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_bumpC_le
/--
info: 'VacuumTransport.continuous_bumpC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_bumpC
/--
info: 'VacuumTransport.tendsto_bumpC_dil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_bumpC_dil
/--
info: 'VacuumTransport.continuous_bumpC_dil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_bumpC_dil
/--
info: 'VacuumTransport.continuous_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_tau
/--
info: 'VacuumTransport.norm_tau_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_tau_le
/--
info: 'VacuumTransport.norm_dil_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_dil_neg
/--
info: 'VacuumTransport.norm_dil_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_dil_pos
/--
info: 'VacuumTransport.tau_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tau_eq_zero_of_lt
/--
info: 'VacuumTransport.tau_eq_zero_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tau_eq_zero_of_ge
/--
info: 'VacuumTransport.tendsto_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_tau
/--
info: 'VacuumTransport.fourier_vN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_vN
/--
info: 'VacuumTransport.FAnn_vN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.FAnn_vN
/--
info: 'VacuumTransport.eLpNorm_Sj_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_Sj_le
/--
info: 'VacuumTransport.tendsto_fourierInv_dominated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_fourierInv_dominated
/--
info: 'VacuumTransport.tendsto_Sj_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_Sj_apply
/--
info: 'VacuumTransport.tendsto_opA_vN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_opA_vN
/--
info: 'VacuumTransport.fourier_smul2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_smul2_eq
/--
info: 'VacuumTransport.integrable_conv_integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_conv_integrand
/--
info: 'VacuumTransport.exists_weighted_conv_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_weighted_conv_bound
/--
info: 'VacuumTransport.tendsto_opA_smul2_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_opA_smul2_approx
/--
info: 'VacuumTransport.continuous_bc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_bc
/--
info: 'VacuumTransport.tendsto_bc_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.tendsto_bc_approx
/--
info: 'VacuumTransport.bony_commutator_M7_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bony_commutator_M7_schwartz
/--
info: 'VacuumTransport.commut_realA_eq_bc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.commut_realA_eq_bc
/--
info: 'VacuumTransport.bony_commutator_M7_cc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bony_commutator_M7_cc
/--
info: 'VacuumTransport.continuous_commut_realA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_commut_realA
/--
info: 'VacuumTransport.bony_commutator_M7_localized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bony_commutator_M7_localized
/--
info: 'VacuumTransport.contDiffOn_cubicSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_cubicSym
/--
info: 'VacuumTransport.cubicSym_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubicSym_hom
/--
info: 'VacuumTransport.cubicSym_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubicSym_neg
/--
info: 'VacuumTransport.abs_cubicSym_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.abs_cubicSym_le
/--
info: 'VacuumTransport.cubicSym_not_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubicSym_not_linear
/--
info: 'VacuumTransport.integrable_fourier_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_fourier_conv
/--
info: 'VacuumTransport.fourier_AS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_AS
/--
info: 'VacuumTransport.bony_m7_nonlinear_odd_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bony_m7_nonlinear_odd_witness
/-! ### `VacuumTransport/HarmonicAnalysis/CalderonZygmund.lean` -/

/--
info: 'VacuumTransport.measurable_dyIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_dyIdx
/--
info: 'VacuumTransport.measurableSet_dyCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurableSet_dyCube
/--
info: 'VacuumTransport.mem_dyCube_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mem_dyCube_self
/--
info: 'VacuumTransport.mem_dyCube_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mem_dyCube_iff
/--
info: 'VacuumTransport.dyIdx_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dyIdx_eq_of_le
/--
info: 'VacuumTransport.dyCube_eq_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dyCube_eq_preimage
/--
info: 'VacuumTransport.volume_dyCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_dyCube
/--
info: 'VacuumTransport.volume_dyCube_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_dyCube_ne_zero
/--
info: 'VacuumTransport.volume_dyCube_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_dyCube_ne_top
/--
info: 'VacuumTransport.volume_dyCube_pred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_dyCube_pred
/--
info: 'VacuumTransport.norm_sub_dyCenter_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_sub_dyCenter_le
/--
info: 'VacuumTransport.norm_sub_le_of_mem_dyCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_sub_le_of_mem_dyCube
/--
info: 'VacuumTransport.cubeAvg_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubeAvg_congr
/--
info: 'VacuumTransport.measurable_cubeAvg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_cubeAvg
/--
info: 'VacuumTransport.measurableSet_czSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurableSet_czSet
/--
info: 'VacuumTransport.cubeAvg_le_volume_inv_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubeAvg_le_volume_inv_mul
/--
info: 'VacuumTransport.exists_cubeAvg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_cubeAvg_le
/--
info: 'VacuumTransport.bddBelow_czGen_set' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bddBelow_czGen_set
/--
info: 'VacuumTransport.lt_cubeAvg_czGen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lt_cubeAvg_czGen
/--
info: 'VacuumTransport.cubeAvg_le_of_lt_czGen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.cubeAvg_le_of_lt_czGen
/--
info: 'VacuumTransport.czGen_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czGen_le
/--
info: 'VacuumTransport.czKey_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czKey_eq_of_mem
/--
info: 'VacuumTransport.mem_labCube_czKey' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.mem_labCube_czKey
/--
info: 'VacuumTransport.czSet_eq_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czSet_eq_biUnion
/--
info: 'VacuumTransport.czLabels_pairwiseDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czLabels_pairwiseDisjoint
/--
info: 'VacuumTransport.czLabels_countable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czLabels_countable
/--
info: 'VacuumTransport.measurableSet_labCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurableSet_labCube
/--
info: 'VacuumTransport.measurable_czGen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_czGen
/--
info: 'VacuumTransport.measurable_czKey' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_czKey
/--
info: 'VacuumTransport.ae_tendsto_dyadic_lintegral_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ae_tendsto_dyadic_lintegral_sub
/--
info: 'VacuumTransport.ae_enorm_le_of_notMem_czSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ae_enorm_le_of_notMem_czSet
/--
info: 'VacuumTransport.enorm_labAvg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_labAvg_le
/--
info: 'VacuumTransport.czGood_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czGood_of_mem
/--
info: 'VacuumTransport.czGood_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czGood_of_notMem
/--
info: 'VacuumTransport.volume_inv_mul_lintegral_czCube_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_inv_mul_lintegral_czCube_le
/--
info: 'VacuumTransport.lintegral_czCube_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_czCube_le
/--
info: 'VacuumTransport.enorm_labAvg_czKey_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_labAvg_czKey_le
/--
info: 'VacuumTransport.czGood_of_mem_labCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czGood_of_mem_labCube
/--
info: 'VacuumTransport.czSet_eq_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czSet_eq_iUnion
/--
info: 'VacuumTransport.pairwise_disjoint_czLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pairwise_disjoint_czLabels
/--
info: 'VacuumTransport.lintegral_czSet_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_czSet_eq_tsum
/--
info: 'VacuumTransport.volume_czSet_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_czSet_eq_tsum
/--
info: 'VacuumTransport.aestronglyMeasurable_czGood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aestronglyMeasurable_czGood
/--
info: 'VacuumTransport.ae_enorm_czGood_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ae_enorm_czGood_le
/--
info: 'VacuumTransport.lintegral_czGood_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_czGood_le
/--
info: 'VacuumTransport.lintegral_czGood_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_czGood_sq_le
/--
info: 'VacuumTransport.setIntegral_sub_czGood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.setIntegral_sub_czGood
/--
info: 'VacuumTransport.lintegral_sub_czGood_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_sub_czGood_le
/--
info: 'VacuumTransport.ofReal_mul_volume_labCube_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ofReal_mul_volume_labCube_le
/--
info: 'VacuumTransport.eq_czGood_add_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eq_czGood_add_tsum
/--
info: 'VacuumTransport.calderon_zygmund_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.calderon_zygmund_decomp
/--
info: 'VacuumTransport.kconv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kconv_apply
/--
info: 'VacuumTransport.aestronglyMeasurable_kconv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aestronglyMeasurable_kconv
/--
info: 'VacuumTransport.aestronglyMeasurable_comp_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aestronglyMeasurable_comp_sub_left
/--
info: 'VacuumTransport.kconv_congr_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kconv_congr_left
/--
info: 'VacuumTransport.kconv_congr_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kconv_congr_right
/--
info: 'VacuumTransport.enorm_kconv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_kconv_le
/--
info: 'VacuumTransport.lintegral_comp_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_comp_sub_left
/--
info: 'VacuumTransport.lintegral_kabs_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_kabs_rpow_le
/--
info: 'VacuumTransport.eLpNorm_kconv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_kconv_le
/--
info: 'VacuumTransport.HormanderCondition.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.HormanderCondition.congr
/--
info: 'VacuumTransport.czBallConst_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czBallConst_ne_top
/--
info: 'VacuumTransport.volume_labBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_labBall
/--
info: 'VacuumTransport.measurableSet_czStar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurableSet_czStar
/--
info: 'VacuumTransport.volume_czStar_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_czStar_le
/--
info: 'VacuumTransport.lintegral_compl_labBall_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_compl_labBall_le
/--
info: 'VacuumTransport.measurable_czGood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.measurable_czGood
/--
info: 'VacuumTransport.integrable_czGood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_czGood
/--
info: 'VacuumTransport.ofReal_mul_tsum_volume_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ofReal_mul_tsum_volume_le
/--
info: 'VacuumTransport.enorm_kconv_bad_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_kconv_bad_le
/--
info: 'VacuumTransport.lintegral_compl_czStar_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_compl_czStar_le
/--
info: 'VacuumTransport.czWeakConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czWeakConst_pos
/--
info: 'VacuumTransport.memLp_two_czGood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.memLp_two_czGood
/--
info: 'VacuumTransport.czWeak_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czWeak_core
/--
info: 'VacuumTransport.calderon_zygmund_weak_one_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.calderon_zygmund_weak_one_one
/--
info: 'VacuumTransport.convGood_of_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.convGood_of_integrable
/--
info: 'VacuumTransport.convGood_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.convGood_of_bound
/--
info: 'VacuumTransport.ConvGood.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ConvGood.add
/--
info: 'VacuumTransport.convGood_of_memLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.convGood_of_memLp
/--
info: 'VacuumTransport.czOp_of_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czOp_of_good
/--
info: 'VacuumTransport.czOp_of_not_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czOp_of_not_good
/--
info: 'VacuumTransport.aemeasurable_czOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aemeasurable_czOp
/--
info: 'VacuumTransport.czOp_aeSubadditive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czOp_aeSubadditive
/--
info: 'VacuumTransport.czOp_weakTypeBound_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czOp_weakTypeBound_one
/--
info: 'VacuumTransport.czOp_weakTypeBound_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.czOp_weakTypeBound_two
/--
info: 'VacuumTransport.eLpNorm_kconv_le_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_kconv_le_low
/--
info: 'VacuumTransport.ktrans_ktrans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.ktrans_ktrans
/--
info: 'VacuumTransport.integrable_ktrans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_ktrans
/--
info: 'VacuumTransport.hormanderCondition_ktrans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hormanderCondition_ktrans
/--
info: 'VacuumTransport.holderConjugate_ennreal_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.holderConjugate_ennreal_ofReal
/--
info: 'VacuumTransport.integral_kconv_ktrans_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integral_kconv_ktrans_mul
/--
info: 'VacuumTransport.eLpNorm_kconv_ktrans_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_kconv_ktrans_le
/--
info: 'VacuumTransport.calderon_zygmund_Lp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.calderon_zygmund_Lp_bound
/-! ### `VacuumTransport/HarmonicAnalysis/CapPartition.lean` -/

/--
info: 'VacuumTransport.contDiff_sbump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_sbump
/--
info: 'VacuumTransport.sbump_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sbump_eq_one
/--
info: 'VacuumTransport.sbump_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sbump_eq_zero
/--
info: 'VacuumTransport.sbump_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sbump_nonneg
/--
info: 'VacuumTransport.sbump_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sbump_le_one
/--
info: 'VacuumTransport.lt_of_sbump_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lt_of_sbump_ne_zero
/--
info: 'VacuumTransport.contDiff_bumpSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_bumpSq
/--
info: 'VacuumTransport.bumpSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bumpSq_nonneg
/--
info: 'VacuumTransport.bumpSq_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.bumpSq_le_one
/--
info: 'VacuumTransport.hasCompactSupport_bumpSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.hasCompactSupport_bumpSq
/--
info: 'VacuumTransport.exists_bound_bumpSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_bound_bumpSq
/--
info: 'VacuumTransport.exists_bound_iteratedFDeriv_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_bound_iteratedFDeriv_closedBall
/--
info: 'VacuumTransport.norm_iteratedFDeriv_mul_le_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_mul_le_of_bounds
/--
info: 'VacuumTransport.volume_ball_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_ball_eq
/--
info: 'VacuumTransport.volume_closedBall_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_closedBall_eq
/--
info: 'VacuumTransport.packing_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.packing_le
/--
info: 'VacuumTransport.volume_unitBall_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_unitBall_ne_zero
/--
info: 'VacuumTransport.volume_unitBall_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.volume_unitBall_ne_top
/--
info: 'VacuumTransport.real_of_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.real_of_packing
/--
info: 'VacuumTransport.pow_sub_pow_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.pow_sub_pow_le_of_le
/--
info: 'VacuumTransport.IsCapNet.card_mul_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsCapNet.card_mul_pow_le
/--
info: 'VacuumTransport.IsCapNet.card_filter_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.IsCapNet.card_filter_le
/--
info: 'VacuumTransport.exists_maximal_capNet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_maximal_capNet
/--
info: 'VacuumTransport.norm_iteratedFDeriv_zero_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_zero_fun
/--
info: 'VacuumTransport.iteratedFDeriv_sub_const_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.iteratedFDeriv_sub_const_of_ne
/--
info: 'VacuumTransport.norm_iteratedFDeriv_comp_clm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_comp_clm_le
/--
info: 'VacuumTransport.norm_iteratedFDeriv_inv_comp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_inv_comp_le
/--
info: 'VacuumTransport.perpCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.perpCLM_apply
/--
info: 'VacuumTransport.inner_perpCLM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.inner_perpCLM
/--
info: 'VacuumTransport.norm_sq_eq_perp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_sq_eq_perp
/--
info: 'VacuumTransport.norm_perpCLM_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_perpCLM_le
/--
info: 'VacuumTransport.inner_capT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.inner_capT
/--
info: 'VacuumTransport.norm_capT_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_capT_sq
/--
info: 'VacuumTransport.capT_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capT_ne_zero
/--
info: 'VacuumTransport.norm_dirN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_dirN
/--
info: 'VacuumTransport.dirN_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dirN_smul
/--
info: 'VacuumTransport.inner_dirN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.inner_dirN
/--
info: 'VacuumTransport.contDiff_gS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_gS
/--
info: 'VacuumTransport.contDiff_gS2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_gS2
/--
info: 'VacuumTransport.dirN_capT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.dirN_capT
/--
info: 'VacuumTransport.contDiff_dirN_capT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_dirN_capT
/--
info: 'VacuumTransport.exists_bound_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.exists_bound_normalizer
/--
info: 'VacuumTransport.norm_iteratedFDeriv_dirN_capT_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_dirN_capT_le
/--
info: 'VacuumTransport.norm_iteratedFDeriv_capH_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_iteratedFDeriv_capH_le
/--
info: 'VacuumTransport.norm_sq_perp_le_of_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_sq_perp_le_of_near
/--
info: 'VacuumTransport.capBumpR_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capBumpR_nonneg
/--
info: 'VacuumTransport.capBumpR_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capBumpR_le_one
/--
info: 'VacuumTransport.norm_smul_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_smul_inv_sq
/--
info: 'VacuumTransport.capBumpR_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capBumpR_eq_one
/--
info: 'VacuumTransport.capBumpR_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capBumpR_eq_zero
/--
info: 'VacuumTransport.norm_sq_lt_of_capBumpR_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_sq_lt_of_capBumpR_ne_zero
/--
info: 'VacuumTransport.capSum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capSum_nonneg
/--
info: 'VacuumTransport.one_le_capSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.one_le_capSum
/--
info: 'VacuumTransport.capPart_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capPart_nonneg
/--
info: 'VacuumTransport.sum_capPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.sum_capPart
/--
info: 'VacuumTransport.capPart_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capPart_le_one
/--
info: 'VacuumTransport.capPart_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capPart_smul
/--
info: 'VacuumTransport.capBumpR_eq_zero_of_inner_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capBumpR_eq_zero_of_inner_nonpos
/--
info: 'VacuumTransport.capPart_eq_zero_of_inner_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capPart_eq_zero_of_inner_nonpos
/--
info: 'VacuumTransport.capProfR_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capProfR_chart
/--
info: 'VacuumTransport.capProfR_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capProfR_bounds
/-! ### `VacuumTransport/HarmonicAnalysis/CaplocTrilinear.lean` -/

/--
info: 'VacuumTransport.continuous_fourier_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_fourier_schwartz
/--
info: 'VacuumTransport.integrable_fourier_schwartz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_fourier_schwartz
/--
info: 'VacuumTransport.fourierChar_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourierChar_mul
/--
info: 'VacuumTransport.integrable_mul_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_mul_fourier
/--
info: 'VacuumTransport.triForm_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.triForm_prod
/--
info: 'VacuumTransport.symbolOp_modulate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symbolOp_modulate
/--
info: 'VacuumTransport.symbolOp_schwartz_eq_kconv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.symbolOp_schwartz_eq_kconv
/--
info: 'VacuumTransport.enorm_integral_mul3_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_integral_mul3_le
/--
info: 'VacuumTransport.eLpNorm_comp_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_comp_sub_right
/--
info: 'VacuumTransport.enorm_triForm_modulated_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_triForm_modulated_le
/--
info: 'VacuumTransport.norm_modSym_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_modSym_le
/--
info: 'VacuumTransport.triForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.triForm_eq
/--
info: 'VacuumTransport.continuous_triDens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_triDens
/--
info: 'VacuumTransport.norm_triDens_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_triDens_le
/--
info: 'VacuumTransport.continuous_modSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_modSym
/--
info: 'VacuumTransport.integrable_superposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_superposition
/--
info: 'VacuumTransport.enorm_triForm_superposition_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.enorm_triForm_superposition_le
/--
info: 'VacuumTransport.boxCut_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.boxCut_apply
/--
info: 'VacuumTransport.inner_symm_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.inner_symm_comm
/--
info: 'VacuumTransport.fourierInv_boxCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourierInv_boxCut
/--
info: 'VacuumTransport.eLpNorm_fourierInv_boxCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_fourierInv_boxCut
/--
info: 'VacuumTransport.aniso_selfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aniso_selfAdjoint
/--
info: 'VacuumTransport.inner_jn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.inner_jn
/--
info: 'VacuumTransport.norm_le_norm_jn_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_le_norm_jn_left
/--
info: 'VacuumTransport.norm_le_norm_jn_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_le_norm_jn_right
/--
info: 'VacuumTransport.continuous_pr₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_pr₁
/--
info: 'VacuumTransport.continuous_pr₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.continuous_pr₂
/--
info: 'VacuumTransport.integrable_capJ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_capJ
/--
info: 'VacuumTransport.capJ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capJ_nonneg
/--
info: 'VacuumTransport.capConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capConst_nonneg
/--
info: 'VacuumTransport.lintegral_fourierInv_joint_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.lintegral_fourierInv_joint_le
/--
info: 'VacuumTransport.caploc_trilinear_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.caploc_trilinear_bound
/--
info: 'VacuumTransport.capOp_eq_symbolOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.capOp_eq_symbolOp
/--
info: 'VacuumTransport.fourier_capOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.fourier_capOp
/--
info: 'VacuumTransport.triForm_capOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.triForm_capOp
/--
info: 'VacuumTransport.caploc_trilinear_bound_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.caploc_trilinear_bound_caps
/--
info: 'VacuumTransport.three_inv_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.three_inv_sum
/--
info: 'VacuumTransport.caploc_trilinear_bound_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.caploc_trilinear_bound_three
/--
info: 'VacuumTransport.CollarCaplocData.collar_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.CollarCaplocData.collar_bound
/-! ### `VacuumTransport/HarmonicAnalysis/Commutators.lean` -/

/--
info: 'VacuumTransport.aestronglyMeasurable_momentKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.aestronglyMeasurable_momentKer
/--
info: 'VacuumTransport.convExists_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.convExists_iff
/--
info: 'VacuumTransport.kcomm_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.kcomm_eq_integral
/--
info: 'VacuumTransport.norm_kcomm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_kcomm_le
/--
info: 'VacuumTransport.eLpNorm_kcomm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_kcomm_le
/--
info: 'VacuumTransport.integrable_one_add_norm_m' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_one_add_norm_m
/--
info: 'VacuumTransport.commConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.commConst_nonneg
/--
info: 'VacuumTransport.integrable_dyKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_dyKernel
/--
info: 'VacuumTransport.integral_dyMajor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integral_dyMajor
/--
info: 'VacuumTransport.integrable_dyMajor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.integrable_dyMajor
/--
info: 'VacuumTransport.norm_momentKer_dyKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.norm_momentKer_dyKernel_le
/--
info: 'VacuumTransport.eLpNorm_momentKer_dyKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_momentKer_dyKernel_le
/--
info: 'VacuumTransport.eLpNorm_kcomm_dyKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_kcomm_dyKernel_le
/--
info: 'VacuumTransport.eLpNorm_commutator_lpDelta_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.eLpNorm_commutator_lpDelta_le
/--
info: 'VacuumTransport.contDiffOn_invSym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiffOn_invSym
/--
info: 'VacuumTransport.contDiff_dyPiece_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.contDiff_dyPiece_of_smooth
/--
info: 'VacuumTransport.invProfileS_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms _root_.VacuumTransport.invProfileS_apply
