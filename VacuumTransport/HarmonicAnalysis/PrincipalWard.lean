module

public import VacuumTransport.HarmonicAnalysis.AngularPrincipal

/-!
# The real Ward decomposition on the full frequency hyperplane

The Hessian reconstructs the wave symbol times a matrix up to an explicit
pure gauge. Torus Ward then moves that gauge onto the other two slots.
The factors remain smooth at the characteristic cone and the origin.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Matrix

noncomputable section
namespace VacuumTransport.Principal

open Microlocal SchwartzPDE

variable {m : ℕ} [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin m)

variable (b : LorentzMetric m)

/-- The linear first-order gauge associated to the linearized Ricci tensor. -/
def gauge (A : FI m) (ξ : E) : Cov m :=
  contrI b.inv (unit A) (toCov ξ) - (trbI b.inv (unit A) / 2) • toCov ξ

/-- The fixed matrix multipliers inverting trace reversal and index raising. -/
def recover (P : FI m) : Mat m := QL_g b LinearMap.id (Eu P)

lemma recover_pop (hm : (m : ℝ) ≠ 2) (U : Mat m) (ξ : Cov m) :
    (2 : ℝ) • Ric_g b ξ U = QL_g b LinearMap.id (Pop_g b ξ U) := by
  rw [(hessian_eq_neg_raise_trRev_ricci_g b ξ U).2 hm, smul_smul]
  simp only [QL_g, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    trRevInvLowerL, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  ring

/-- The wave symbol on each symmetric unit, modulo its gauge, is a constant
linear combination of entries of the principal symbol. -/
theorem reconstruct (hm : (m : ℝ) ≠ 2) (A : FI m) (ξ : E) :
    qb_g b (toCov ξ) • unit A = sym (toCov ξ) (gauge b A ξ) +
      ∑ P : FI m, coefficient b P A ξ • recover b P := by
  have h := recover_pop b hm (unit A) (toCov ξ)
  rw [Ric_g, two_RicI, symI_eq_sym] at h
  change qbI b.inv (toCov ξ) • unit A = sym (toCov ξ) (gauge b A ξ) + _
  rw [add_comm, ← sub_eq_iff_eq_add]
  refine h.trans ?_
  set V := Pop_g b (toCov ξ) (unit A)
  conv_lhs => rw [Matrix.matrix_eq_sum_single V]
  simp only [map_sum, Fintype.sum_prod_type, coefficient_pop, recover, Eu]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

omit [NeZero m] in
private lemma rankOne_add_matrix (ξ : Cov m) (U W : Mat m) :
    rankOne ξ (U + W) = rankOne ξ U + rankOne ξ W := by
  funext α
  exact smul_add _ _ _

omit [NeZero m] in
private lemma rankOne_smul_matrix (ξ : Cov m) (r : ℝ) (U : Mat m) :
    rankOne ξ (r • U) = r • rankOne ξ U := by
  funext α
  exact smul_comm (ξ α) r U

/-- Linear extension in the first polarization using the symmetric projection. -/
def vertexLin (B C : FI m) (ξ η ζ : E) : Mat m →ₗ[ℝ] ℝ where
  toFun U := -Vcyc b.mat (symPart U) (unit B) (unit C)
    (rankOne (toCov ξ) (symPart U)) (rankOne (toCov η) (unit B)) (rankOne (toCov ζ) (unit C))
  map_add' U W := by
    simp only [Vcyc, symPart_add, rankOne_add_matrix, dCform_add_dir,
      dCform_add_right, dCform_add_left]
    ring
  map_smul' r U := by
    simp only [Vcyc, symPart_smul, rankOne_smul_matrix, dCform_smul_dir,
      dCform_smul_right, dCform_smul_left, RingHom.id_apply, smul_eq_mul]
    ring

lemma vertexLin_apply (B C : FI m) (ξ η ζ : E) (U : Mat m) :
    vertexLin b B C ξ η ζ U =
      Vhat_g b (toCov ξ) (toCov η) (toCov ζ) (symPart U) (unit B) (unit C) := by
  simp only [vertexLin, LinearMap.coe_mk, AddHom.coe_mk,
    Vcyc_rankOne _ _ _ _ (symPart_isSymm _) (unit_symm _) (unit_symm _), neg_neg]

def vertexD₁ (P B C : FI m) (ξ η ζ : E) : ℝ :=
  Vhat_g b (toCov ξ) (toCov η) (toCov ζ) (symPart (recover b P)) (unit B) (unit C)

def vertexD₂ (A P C : FI m) (ξ _η ζ : E) : ℝ :=
  -ellI b.inv (toCov ξ) (gauge b A ξ) (toCov ζ) (unit C) P.1 P.2

def vertexD₃ (A B P : FI m) (ξ η _ζ : E) : ℝ :=
  -ellI b.inv (toCov ξ) (gauge b A ξ) (toCov η) (unit B) P.1 P.2

lemma ell_symm (A B : FI m) (ξ η : E) :
    IsSymmM (ellI b.inv (toCov ξ) (gauge b A ξ) (toCov η) (unit B)) := by
  intro i j
  rw [ellI, symI_eq_sym, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, (unit_symm B) i j, (sym_isSymm _ _) i j]

lemma ward_pair {W : Mat m} (hW : IsSymmM W) (A : FI m) (ξ : E) :
    -PformI b.inv b.jb (toCov ξ) W (unit A) =
      ∑ P : FI m, coefficient b P A ξ * (-W P.1 P.2) := by
  rw [PformI_symm _ _ b.inv_symM, ← Pform_g, Pform_g_eq_frob b _ _ hW]
  simp only [frob, Fintype.sum_prod_type, coefficient_pop, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- On the frequency hyperplane the wave-symbol multiple of the vertex belongs
to the sum of the three principal ideals, with fixed smooth quadratic factors. -/
theorem vertex_Pop (hm : (m : ℝ) ≠ 2) (A B C : FI m) {ξ η ζ : E}
    (h : ξ + η + ζ = 0) :
    qb_g b (toCov ξ) * Vhat_g b (toCov ξ) (toCov η) (toCov ζ) (unit A) (unit B) (unit C) =
      (∑ P : FI m, coefficient b P A ξ * vertexD₁ b P B C ξ η ζ) +
      (∑ P : FI m, coefficient b P B η * vertexD₂ b A P C ξ η ζ) +
      (∑ P : FI m, coefficient b P C ζ * vertexD₃ b A B P ξ η ζ) := by
  have hp : toCov ξ + toCov η + toCov ζ = 0 := congrArg toCov h
  have hv := torus_ward b.inv_symM b.jb hp (gauge b A ξ) (unit_symm B) (unit_symm C)
  rw [symI_eq_sym, sub_eq_add_neg,
    ward_pair b (ell_symm b A B ξ η), ward_pair b (ell_symm b A C ξ ζ)] at hv
  have hu := congrArg (vertexLin b B C ξ η ζ) (reconstruct b hm A ξ)
  simp only [map_smul, smul_eq_mul, map_add, map_sum, vertexLin_apply,
    symPart_of_isSymm (unit_symm _), symPart_of_isSymm (sym_isSymm _ _)] at hu
  rw [hu]
  change Vhat_g b (toCov ξ) (toCov η) (toCov ζ) (sym (toCov ξ) (gauge b A ξ)) (unit B)
    (unit C) = _ at hv
  rw [hv]
  unfold vertexD₁ vertexD₂ vertexD₃
  ac_rfl

omit [NeZero m] in
private lemma smooth_bilinear {f : Cov m → Cov m → ℝ} (hf : IsBilinCov f)
    {x y : E × E × E → Cov m} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun p => f (x p) (y p)) := by
  let L : Cov m →ₗ[ℝ] Cov m →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ f hf.add_left hf.smul_left hf.add_right (fun r x y => hf.smul_right r x y)
  let M : Cov m →L[ℝ] Cov m →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)
  exact (M.contDiff.comp hx).clm_apply hy

lemma smooth_Vhat (U V W : Mat m) :
    ContDiff ℝ ∞ (fun p : E × E × E =>
      Vhat_g b (toCov p.1) (toCov p.2.1) (toCov p.2.2) U V W) := by
  have hx : ContDiff ℝ ∞ (fun p : E × E × E => toCov p.1) :=
    contDiff_toCov.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun p : E × E × E => toCov p.2.1) :=
    contDiff_toCov.comp (contDiff_fst.comp contDiff_snd)
  have hz : ContDiff ℝ ∞ (fun p : E × E × E => toCov p.2.2) :=
    contDiff_toCov.comp (contDiff_snd.comp contDiff_snd)
  exact (((smooth_bilinear (isBilin_dBformI b.inv b.jb U V W) hy hz).add
    (smooth_bilinear (isBilin_dBformI b.inv b.jb V W U) hz hx)).add
    (smooth_bilinear (isBilin_dBformI b.inv b.jb W U V) hx hy)).neg

private def contraction (A : FI m) : Cov m →L[ℝ] Cov m :=
  LinearMap.toContinuousLinearMap {
    toFun := contrI b.inv (unit A)
    map_add' := fun x y => contrI_add_right _ _ x y
    map_smul' := fun r x => contrI_smul_right _ _ x r }

lemma gauge_smooth (A : FI m) : ContDiff ℝ ∞ (gauge b A) :=
  ((contraction b A).contDiff.comp contDiff_toCov).sub
    (contDiff_toCov.const_smul (trbI b.inv (unit A) / 2))

private lemma smooth_ell (A B P : FI m) {x y : E × E × E → E}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun p =>
      ellI b.inv (toCov (x p)) (gauge b A (x p)) (toCov (y p)) (unit B) P.1 P.2) := by
  have hb : IsBilinCov (bdotI b.inv) := {
    add_left := fun _ _ _ => bdotI_add_left _ _ _ _
    add_right := fun _ _ _ => bdotI_add_right _ _ _ _
    smul_left := fun _ _ _ => bdotI_smul_left _ _ _ _
    smul_right := fun _ _ _ => bdotI_smul_right _ _ _ _ }
  have hv := (gauge_smooth b A).comp hx
  have h₁ := smooth_bilinear hb (contDiff_toCov.comp hy) hv
  have h₂ := contDiff_pi.mp (contDiff_toCov.comp hx)
  have h₃ := contDiff_pi.mp ((contraction b B).contDiff.comp hv)
  exact (h₁.mul (contDiff_const (c := unit B P.1 P.2))).add
    (((h₂ P.1).mul (h₃ P.2)).add ((h₃ P.1).mul (h₂ P.2)))

theorem vertexD₁_smooth (A B C : FI m) :
    ContDiff ℝ ∞ (fun p : E × E × E => vertexD₁ b A B C p.1 p.2.1 p.2.2) :=
  smooth_Vhat b _ _ _

theorem vertexD₂_smooth (A B C : FI m) :
    ContDiff ℝ ∞ (fun p : E × E × E => vertexD₂ b A B C p.1 p.2.1 p.2.2) :=
  (smooth_ell b A C B contDiff_fst (contDiff_snd.comp contDiff_snd)).neg

theorem vertexD₃_smooth (A B C : FI m) :
    ContDiff ℝ ∞ (fun p : E × E × E => vertexD₃ b A B C p.1 p.2.1 p.2.2) :=
  (smooth_ell b A B C contDiff_fst (contDiff_fst.comp contDiff_snd)).neg

lemma gauge_smul (A : FI m) (r : ℝ) (ξ : E) :
    gauge b A (r • ξ) = r • gauge b A ξ := by
  rw [gauge, gauge, show toCov (r • ξ) = r • toCov ξ from rfl,
    contrI_smul_right, smul_sub, smul_comm _ r]

lemma Vhat_smul (U V W : Mat m) (r : ℝ) (ξ η ζ : Cov m) :
    Vhat_g b (r • ξ) (r • η) (r • ζ) U V W =
      r ^ 2 * Vhat_g b ξ η ζ U V W := by
  rw [Vhat_g, VhatI, Vhat_g, VhatI,
    (isBilin_dBformI b.inv b.jb U V W).smul_smul,
    (isBilin_dBformI b.inv b.jb V W U).smul_smul,
    (isBilin_dBformI b.inv b.jb W U V).smul_smul]
  ring

lemma ell_smul (A B : FI m) (r : ℝ) (ξ η : E) :
    ellI b.inv (toCov (r • ξ)) (gauge b A (r • ξ)) (toCov (r • η)) (unit B) =
      r ^ 2 • ellI b.inv (toCov ξ) (gauge b A ξ) (toCov η) (unit B) := by
  rw [gauge_smul, show toCov (r • ξ) = r • toCov ξ from rfl,
    show toCov (r • η) = r • toCov η from rfl, ellI, ellI, bdotI_smul_left,
    bdotI_smul_right, contrI_smul_right, symI_smul_left, symI_smul_right,
    smul_add, smul_smul, smul_smul, pow_two, mul_assoc]

theorem vertexD₁_smul (A B C : FI m) (r : ℝ) (ξ η ζ : E) :
    vertexD₁ b A B C (r • ξ) (r • η) (r • ζ) = r ^ 2 * vertexD₁ b A B C ξ η ζ :=
  Vhat_smul b _ _ _ r (toCov ξ) (toCov η) (toCov ζ)

theorem vertexD₂_smul (A B C : FI m) (r : ℝ) (ξ η ζ : E) :
    vertexD₂ b A B C (r • ξ) (r • η) (r • ζ) = r ^ 2 * vertexD₂ b A B C ξ η ζ := by
  rw [vertexD₂, vertexD₂, ell_smul, Matrix.smul_apply, smul_eq_mul, mul_neg]

theorem vertexD₃_smul (A B C : FI m) (r : ℝ) (ξ η ζ : E) :
    vertexD₃ b A B C (r • ξ) (r • η) (r • ζ) = r ^ 2 * vertexD₃ b A B C ξ η ζ := by
  rw [vertexD₃, vertexD₃, ell_smul, Matrix.smul_apply, smul_eq_mul, mul_neg]

end VacuumTransport.Principal
