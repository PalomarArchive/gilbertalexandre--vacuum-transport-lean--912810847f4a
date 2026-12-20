module

public import VacuumTransport.VacuumSequence.Localized

/-!
# Symmetric components of the local action

A matrix component of the vacuum equation is tested in the symmetrized direction.
The polarization identities below keep the first variation diagonal on the actual
symmetric gradient, without imposing the ordered Euler–Lagrange equations.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

open Finset

lemma arr_eq_sum (X : Arr m) : X = ∑ a, rankOne (Pi.single a 1) (X a) := by
  funext b
  simp [rankOne, Finset.sum_apply, Pi.single_apply, ite_smul]

lemma rankOne_Eu (a : Fin m) (P : FI m) :
    rankOne (Pi.single a 1) (Eu P) = unitArr a P.1 P.2 := by
  funext b
  simp [rankOne, unitArr, Pi.single_apply, ite_smul, Eu]

lemma rankOne_symEu [NeZero m] (a : Fin m) (P : FI m) :
    rankOne (Pi.single a 1) (symPart (Eu P)) =
      (1 / 2 : ℝ) • (unitArr a P.1 P.2 + unitArr a P.2 P.1) := by
  rw [SymGaugeFreeData.symPart_Eu]
  funext b
  simp [rankOne, unitArr, Pi.single_apply, ite_smul, Eu]

lemma lin_arr_sum (B : Arr m → ℝ) (hadd : ∀ X Y, B (X + Y) = B X + B Y)
    (hmul : ∀ (r : ℝ) X, B (r • X) = r * B X) (X : Arr m) :
    B X = ∑ P : FI m, ∑ a, X a P.1 P.2 * B (unitArr a P.1 P.2) := by
  rw [lin_arr_expand B hadd hmul X, sum_comm, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_comm

lemma lin_mat_sum (B : Mat m → ℝ) (hadd : ∀ X Y, B (X + Y) = B X + B Y)
    (hmul : ∀ (r : ℝ) X, B (r • X) = r * B X) (X : Mat m) :
    B X = ∑ P : FI m, X P.1 P.2 * B (Eu P) := by
  conv_lhs => rw [mat_eq_sum_single X]
  rw [sum_of_additive B hadd]
  exact sum_congr rfl fun P _ => hmul _ _

lemma dC_dir_sum (A V : Mat m) (X Y : Arr m) :
    dCform A V X Y = ∑ P : FI m, V P.1 P.2 * dCform A (Eu P) X Y :=
  lin_mat_sum (fun W => dCform A W X Y)
    (fun _ _ => dCform_add_dir _ _ _ _ _) (fun _ _ => dCform_smul_dir _ _ _ _ _) _

lemma Cform_sum (A : Mat m) (X Y : Arr m) :
    Cform A X Y = ∑ P : FI m, ∑ a, ∑ Q : FI m, ∑ b,
      X a P.1 P.2 * (Y b Q.1 Q.2 * Cform A (unitArr a P.1 P.2) (unitArr b Q.1 Q.2)) := by
  rw [lin_arr_sum (fun Z => Cform A Z Y) (fun _ _ => Cform_add_left _ _ _ _)
    (fun _ _ => Cform_smul_left _ _ _ _) X]
  refine sum_congr rfl fun P _ => sum_congr rfl fun a _ => ?_
  rw [lin_arr_sum (Cform A (unitArr a P.1 P.2)) (Cform_add_right _ _)
      (fun _ _ => Cform_smul_right _ _ _ _) Y]
  simp only [Finset.mul_sum]

lemma dCform_sum (A V : Mat m) (X Y : Arr m) :
    dCform A V X Y = ∑ P : FI m, ∑ a, ∑ Q : FI m, ∑ b,
      X a P.1 P.2 * (Y b Q.1 Q.2 * dCform A V (unitArr a P.1 P.2) (unitArr b Q.1 Q.2)) := by
  rw [lin_arr_sum (fun Z => dCform A V Z Y) (fun _ _ => dCform_add_left _ _ _ _ _)
    (fun _ _ => dCform_smul_left _ _ _ _ _) X]
  refine sum_congr rfl fun P _ => sum_congr rfl fun a _ => ?_
  rw [lin_arr_sum (dCform A V (unitArr a P.1 P.2)) (dCform_add_right _ _ _)
      (fun _ _ => dCform_smul_right _ _ _ _ _) Y]
  simp only [Finset.mul_sum]

lemma Cform_zero_left (A : Mat m) (X : Arr m) : Cform A 0 X = 0 := by
  simpa using Cform_smul_left A 0 X X

lemma Cform_zero_right (A : Mat m) (X : Arr m) : Cform A X 0 = 0 := by
  rw [Cform_comm, Cform_zero_left]

lemma dCform_zero_dir (A : Mat m) (X Y : Arr m) : dCform A 0 X Y = 0 := by
  simpa using dCform_smul_dir A A 0 X Y

lemma dCform_zero_left (A V : Mat m) (X : Arr m) : dCform A V 0 X = 0 := by
  simpa using dCform_smul_left A V 0 X X

lemma dCform_zero_right (A V : Mat m) (X : Arr m) : dCform A V X 0 = 0 := by
  rw [dCform_comm, dCform_zero_left]

variable [NeZero m]

/-- The derivative of the physical coefficient on the two coordinate covectors. -/
def dB (B : LorentzMetric m) (V : Mat m) (a b : Fin m) (P Q : FI m) : ℝ :=
  dBformI B.inv B.jb V (Pi.single a 1) (Eu P) (Pi.single b 1) (Eu Q)

/-- Bilinearity on all arrays follows by differentiating the ordered action form.
This is used only for reconstructing its value on symmetric inputs. -/
lemma bilin_dB (B : LorentzMetric m) {V : Mat m} (hV : IsSymmM V) (ξ ζ : Cov m) :
    IsBilinArr (fun U W => dBformI B.inv B.jb V ξ U ζ W) := by
  have h := fun U W => hasDerivAt_metricBform B hV ξ U ζ W
  constructor
  · intro U U' W
    have he := h (U + U') W
    simp_rw [BformI_add_U] at he
    exact he.unique ((h U W).fun_add (h U' W))
  · intro r U W
    have he := h (r • U) W
    simp_rw [BformI_smul_U] at he
    exact he.unique ((h U W).const_mul r)
  · intro U W W'
    have he := h U (W + W')
    simp_rw [BformI_add_W] at he
    exact he.unique ((h U W).fun_add (h U W'))
  · intro r U W
    have he := h U (r • W)
    simp_rw [BformI_smul_W] at he
    exact he.unique ((h U W).const_mul r)

lemma sum_pair_comm {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    {R : Type*} [AddCommMonoid R] (f : ι → κ → μ → ν → R) :
    ∑ i, ∑ j, ∑ l, ∑ n, f i j l n = ∑ l, ∑ n, ∑ i, ∑ j, f i j l n := by
  rw [← Fintype.sum_prod_type' (f := fun i j => ∑ l, ∑ n, f i j l n),
    ← Fintype.sum_prod_type' (f := fun l n => ∑ i, ∑ j, f i j l n)]
  simp only [← Fintype.sum_prod_type' (α₁ := ι) (α₂ := κ),
    ← Fintype.sum_prod_type' (α₁ := μ) (α₂ := ν)]
  rw [sum_comm]

lemma dC_form_components (B : LorentzMetric m) {V : Mat m} (hV : IsSymmM V)
    {X Y : Arr m} (hX : ∀ a, IsSymmM (X a)) (hY : ∀ a, IsSymmM (Y a)) :
    dCform B.mat V X Y =
      ∑ P : FI m, ∑ Q : FI m, ∑ a, ∑ b, X a P.1 P.2 * Y b Q.1 Q.2 * dB B V a b P Q := by
  have he : dCform B.mat V X Y =
      ∑ a, ∑ b, ∑ P : FI m, ∑ Q : FI m, X a P.1 P.2 * Y b Q.1 Q.2 * dB B V a b P Q := by
    conv_lhs => rw [arr_eq_sum X, arr_eq_sum Y]
    rw [sum_of_additive (fun Z => dCform B.mat V Z _) (fun _ _ => dCform_add_left _ _ _ _ _)]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_of_additive (fun Z => dCform B.mat V _ Z) (fun _ _ => dCform_add_right _ _ _ _ _)]
    refine sum_congr rfl fun b _ => ?_
    rw [dCform_rankOne B hV _ _ (hX a) (hY b)]
    exact (bilin_dB B hV (Pi.single a 1) (Pi.single b 1)).expand (X a) (Y b)
  rw [he, sum_pair_comm]

lemma C_sym_flux (B : LorentzMetric m) (a : Fin m) (P : FI m) {Y : Arr m}
    (hY : ∀ b, IsSymmM (Y b)) :
    (Cform B.mat (unitArr a P.1 P.2) Y + Cform B.mat (unitArr a P.2 P.1) Y) / 2 =
      ∑ Q : FI m, ∑ b, symCoefB B a b P Q * Y b Q.1 Q.2 := by
  have hs : Cform B.mat (rankOne (Pi.single a 1) (symPart (Eu P))) Y =
      (Cform B.mat (unitArr a P.1 P.2) Y + Cform B.mat (unitArr a P.2 P.1) Y) / 2 := by
    rw [rankOne_symEu, Cform_smul_left, Cform_add_left]; ring
  rw [← hs]
  conv_lhs => rw [arr_eq_sum Y]
  rw [sum_of_additive (fun Z => Cform B.mat _ Z) (fun _ _ => Cform_add_right _ _ _ _),
    sum_comm (f := fun Q b => symCoefB B a b P Q * Y b Q.1 Q.2)]
  refine sum_congr rfl fun b _ => ?_
  rw [Cform, mat_inv_eq, ← B.jb_eq_sqrt, Qpol_rankOne B.inv_symM _ _ _ (symPart_isSymm _) (hY b)]
  let T := fun U W => BformI B.inv B.jb (Pi.single a 1) U (Pi.single b 1) W
  have ht : IsBilinArr T := ⟨BformI_add_U _ _ _ _,fun r => BformI_smul_U _ _ r _ _,
    BformI_add_W _ _ _ _,fun r => BformI_smul_W _ _ r _ _⟩
  have h := (ht.symForm.expand_right (Eu P) (Y b))
  simp only [symForm, symPart_of_isSymm (hY b)] at h
  exact h.trans (sum_congr rfl fun Q _ => mul_comm _ _)

end VacuumTransport.Microlocal.VacuumSequence
