module

public import VacuumTransport.VacuumSequence.Components

/-!
# Real trace of the bracket in paired coordinates

The action is evaluated on symmetric metric perturbations. We first
form its directional symbol on arbitrary matrices, then use the range
of the Hermitian density to project to symmetric matrices. Finally the
two spatial derivative terms have equal real trace.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

def principalCov (B : Mat m) (ξ η : Cov m) (U W : Mat m) :=
  Cform B (rankOne ξ U) (rankOne η W)

def variationCov (B V : Mat m) (ξ η : Cov m) (U W : Mat m) :=
  dCform B V (rankOne ξ U) (rankOne η W)

def rawSymbol (B : Mat m) (ξ ax aξ : Cov m) (gx : Fin m → Mat m) (U W : Mat m) :=
  principalCov B ξ ax U W + principalCov B ax ξ U W -
    ∑ r, aξ r * variationCov B (gx r) ξ ξ U W

def rawComponent (B : Mat m) (ξ ax aξ : Cov m) (gx : Fin m → Mat m) (I J : Slot m) :=
  2 * entry B I J * ξ I.2 * ax J.2 -
    ∑ r, aξ r * dEntry B (gx r) I J * ξ I.2 * ξ J.2

lemma rank_add (ξ : Cov m) (V W : Mat m) :
    rankOne ξ (V+W) = rankOne ξ V + rankOne ξ W :=
  funext fun _ => smul_add _ _ _

lemma rank_smul (ξ : Cov m) (t : ℝ) (V : Mat m) :
    rankOne ξ (t • V) = t • rankOne ξ V :=
  funext fun _ => smul_comm _ _ _

lemma principal_bilin (B : Mat m) (ξ η : Cov m) : IsBilinArr (principalCov B ξ η) := by
  constructor <;> intros <;> simp only [principalCov, rank_add, rank_smul,
    Cform_add_left, Cform_add_right, Cform_smul_left, Cform_smul_right]

lemma variation_bilin (B V : Mat m) (ξ η : Cov m) : IsBilinArr (variationCov B V ξ η) := by
  constructor <;> intros <;> simp only [variationCov, rank_add, rank_smul,
    dCform_add_left, dCform_add_right, dCform_smul_left, dCform_smul_right]

lemma raw_bilin (B : Mat m) (ξ ax aξ : Cov m) (gx : Fin m → Mat m) :
    IsBilinArr (rawSymbol B ξ ax aξ gx) :=
  ((principal_bilin B ξ ax).add (principal_bilin B ax ξ)).sub
    (IsBilinArr.finset_sum _ fun r =>
      (variation_bilin B (gx r) ξ ξ).const_mul (aξ r))

lemma rank_eu_coords (ξ : Cov m) (P : FI m) :
    rankOne ξ (Eu P) = ∑ r, ξ r • basisArr (P,r) := by
  calc
    _ = ∑ r, rankOne (Pi.single r 1) (rankOne ξ (Eu P) r) := arr_eq_sum _
    _ = _ := sum_congr rfl fun r _ => by
      change rankOne _ (ξ r • Eu P) = _
      rw [rank_smul, rankOne_Eu]
      rfl

lemma principal_coords (B : Mat m) (ξ η : Cov m) (P Q : FI m) :
    principalCov B ξ η (Eu P) (Eu Q) =
      ∑ i, ∑ j, entry B (P,i) (Q,j) * ξ i * η j := by
  rw [principalCov, rank_eu_coords, rank_eu_coords,
    sum_of_additive (fun X => Cform B X _) (fun _ _ => Cform_add_left _ _ _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_of_additive (Cform B _) (Cform_add_right _ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [Cform_smul_left, Cform_smul_right, entry]
  ring

lemma variation_coords (B V : Mat m) (ξ η : Cov m) (P Q : FI m) :
    variationCov B V ξ η (Eu P) (Eu Q) =
      ∑ i, ∑ j, dEntry B V (P,i) (Q,j) * ξ i * η j := by
  rw [variationCov, rank_eu_coords, rank_eu_coords,
    sum_of_additive (fun X => dCform B V X _) (fun _ _ => dCform_add_left _ _ _ _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_of_additive (dCform B V _) (dCform_add_right _ _ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [dCform_smul_left, dCform_smul_right, dEntry]
  ring

variable [NeZero m]

lemma raw_eq (b : LorentzMetric m) (ξ ax aξ : Cov m) {gx : Fin m → Mat m}
    (hg : ∀ r, IsSymmM (gx r)) {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) :
    rawSymbol b.mat ξ ax aξ gx U W = bracketForm b ξ ax aξ gx U W := by
  rw [rawSymbol, bracketForm]
  congr 1
  · simp only [principalCov, Cform, mat_inv_eq, ← b.jb_eq_sqrt,
      Qpol_rankOne b.inv_symM _ _ _ hU hW, dP_g, dPformI,
      dPcoreI_eq_BcoreI (hG := b.inv_symM), BformI, mul_add]
  · refine sum_congr rfl fun r _ => ?_
    rw [variationCov, dCform_rankOne b (hg r) _ _ hU hW, dBformI_diag]


omit [NeZero m] in
lemma raw_coords (B : Mat m) (ξ ax aξ : Cov m) (gx : Fin m → Mat m) (P Q : FI m) :
    rawSymbol B ξ ax aξ gx (Eu P) (Eu Q) =
      ∑ i, ∑ j, (rawComponent B ξ ax aξ gx (P,i) (Q,j) +
        (entry B (Q,j) (P,i) * ξ j * ax i - entry B (P,i) (Q,j) * ξ i * ax j)) := by
  simp only [rawSymbol, principal_coords, variation_coords, rawComponent, mul_sum]
  rw [sum_comm (f := fun r i => ∑ j, aξ r * (dEntry B (gx r) (P,i) (Q,j) * ξ i * ξ j))]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (f := fun r j => aξ r * (dEntry B (gx r) (P,i) (Q,j) * ξ i * ξ j))]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [entry_sym B (Q,j) (P,i)]
  simp only [mul_assoc]
  ring

omit [NeZero m] in
lemma hermitian_re {M : Matrix (FI m) (FI m) ℂ} (hM : M.IsHermitian) (P Q : FI m) :
    (M P Q).re = (M Q P).re := by
  have h := congrArg Complex.re (Matrix.IsHermitian.apply hM Q P)
  simpa using h

lemma trace_coordinates (b : LorentzMetric m) (ξ ax aξ : Cov m) {gx : Fin m → Mat m}
    (hg : ∀ r, IsSymmM (gx r)) {M : Matrix (FI m) (FI m) ℂ}
    (hM : M.IsHermitian) (hs : ∀ y, IsSymVec (M *ᵥ y)) :
    (symCoefMat (bracketForm b ξ ax aξ gx) * M).trace.re =
      ∑ I, ∑ J, rawComponent b.mat ξ ax aξ gx I J * (M I.1 J.1).re := by
  have h : symCoefMat (bracketForm b ξ ax aξ gx) =
      symCoefMat (rawSymbol b.mat ξ ax aξ gx) := by
    apply Matrix.ext
    intro P Q
    exact congrArg Complex.ofReal (raw_eq b ξ ax aξ hg
      (symPart_isSymm (Eu P)) (symPart_isSymm (Eu Q))).symm
  rw [h, ← trace_coefMat_eq_trace_symCoefMat hM hs (raw_bilin _ _ _ _ _)]
  let F := fun I J : Slot m => entry b.mat I J * ξ I.2 * ax J.2 * (M I.1 J.1).re
  have hh : (∑ I, ∑ J, rawComponent b.mat ξ ax aξ gx I J * (M I.1 J.1).re) =
      ∑ I, ∑ J, (rawComponent b.mat ξ ax aξ gx I J * (M I.1 J.1).re +
        (F J I - F I J)) := by
    simp only [sum_add_distrib, sum_sub_distrib]
    rw [sum_comm (f := fun I J => F J I), sub_self, add_zero]
  rw [hh]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, coefMat, Matrix.of_apply,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun P _ => ?_
  conv_rhs => arg 2; ext i; rw [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [raw_coords]
  simp only [sum_mul, F]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hermitian_re hM Q P]
  ring

end VacuumTransport.Microlocal.VacuumSequence
