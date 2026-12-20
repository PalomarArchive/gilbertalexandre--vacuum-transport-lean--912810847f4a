module

public import VacuumTransport.HarmonicAnalysis.M10Fourier

/-!
# The cubic in symmetric matrix coordinates

The position-space action is expanded using the symmetrized matrix units.
The same real coefficients pair the two frequency covectors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric FourierTransform Finset
open scoped ComplexConjugate SchwartzMap Matrix
namespace VacuumTransport.FlatCubic

open Microlocal SchwartzPDE Microlocal.VacuumSequence
variable {m : ℕ}
local notation "E" => Rm m

lemma resolve_mat {U : Mat m} (h : IsSymmM U) :
    U = ∑ A : FI m, U A.1 A.2 • Principal.unit A := by
  let T : Mat m →ₗ[ℝ] Mat m := ⟨⟨symPart, symPart_add⟩, symPart_smul⟩
  have he : T U = U := by
    change symPart U = _
    ext i j
    rw [symPart_apply, h i j]
    ring
  have e := congrArg T (mat_eq_sum_single U)
  rw [he, map_sum] at e
  simp_rw [map_smul] at e
  exact e

lemma resolve_arr {X : Arr m} (h : ∀ r, IsSymmM (X r)) :
    X = ∑ A : FI m, rankOne (fun r => X r A.1 A.2) (Principal.unit A) := by
  funext r
  rw [Finset.sum_apply]
  exact resolve_mat (h r)

def eArr (A : FI m) (r : Fin m) := rankOne (Pi.single r 1) (Principal.unit A)

lemma resolve_freq (A : FI m) (ξ : Cov m) :
    rankOne ξ (Principal.unit A) = ∑ r, ξ r • eArr A r := by
  funext i
  simp [Finset.sum_apply, eArr, rankOne, Pi.single_apply, ite_smul, smul_ite]

def slotCoeff (g : Mat m) (A B C : FI m) (r s : Fin m) :=
  dCform g (Principal.unit A) (eArr B r) (eArr C s)

def pairedCoeff (g : Mat m) (A B C : FI m) (η ζ : Cov m) :=
  dCform g (Principal.unit A) (rankOne η (Principal.unit B)) (rankOne ζ (Principal.unit C))

lemma pairedCoeff_eq (g : Mat m) (A B C : FI m) (η ζ : Cov m) :
    pairedCoeff g A B C η ζ =
      ∑ r, ∑ s, slotCoeff g A B C r s * (η r * ζ s) := by
  unfold pairedCoeff
  rw [resolve_freq B, resolve_freq C,
    sum_of_additive (fun X => dCform g (Principal.unit A) X _)
      (fun _ _ => dCform_add_left _ _ _ _ _)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_of_additive (dCform _ _ _) (dCform_add_right _ _ _)]
  exact sum_congr rfl fun s _ => by
    rw [dCform_smul_left, dCform_smul_right, slotCoeff]
    ring

lemma expansion (g : Mat m) (U : Mat m) (X Y : Arr m) (hu : IsSymmM U)
    (hx : ∀ r, IsSymmM (X r)) (hy : ∀ s, IsSymmM (Y s)) :
    dCform g U X Y = ∑ A : FI m, ∑ B : FI m, ∑ C : FI m, ∑ r, ∑ s,
      slotCoeff g A B C r s * (U A.1 A.2 * (X r B.1 B.2 * Y s C.1 C.2)) := by
  conv_lhs => rw [resolve_mat hu, resolve_arr hx, resolve_arr hy]
  rw [sum_of_additive (fun V => dCform g V _ _) (fun _ _ => dCform_add_dir _ _ _ _ _)]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_of_additive (fun X => dCform g _ X _) (fun _ _ => dCform_add_left _ _ _ _ _)]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_of_additive (dCform _ _ _) (dCform_add_right _ _ _)]
  refine sum_congr rfl fun C _ => ?_
  rw [dCform_smul_dir, ← pairedCoeff, pairedCoeff_eq]
  simp only [mul_sum]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring

/-- Equality of the physical and Fourier integrals includes both integrability proofs. -/
structure Matched (f : E → ℝ) (g : E × E → ℂ) : Prop where
  pos : Integrable f
  freq : Integrable g
  eq : ((∫ x, f x : ℝ) : ℂ) = ∫ p, g p

lemma Matched.sums {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {g : ι → E × E → ℂ}
    (h : ∀ i, Matched (f i) (g i)) :
    Matched (fun x => ∑ i, f i x) (fun p => ∑ i, g i p) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).pos),
    integrable_finsetSum _ (fun i _ => (h i).freq), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).pos),
    integral_finsetSum _ (fun i _ => (h i).freq), Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => (h i).eq

lemma Matched.scale {f : E → ℝ} {g : E × E → ℂ}
    (h : Matched f g) (c : ℝ) :
    Matched (fun x => c * f x) (fun p => (c : ℂ) * g p) := by
  refine ⟨h.pos.const_mul c, h.freq.const_mul (c : ℂ), ?_⟩
  rw [integral_const_mul, integral_const_mul, Complex.ofReal_mul, h.eq]

lemma match_scalar (a : Angular m) (u v w : Cut m) :
    Matched (allPos a u v w) (allFreq a u v w) :=
  ⟨allPos_integrable a u v w, allFreq_integrable a u v w, all_integral a u v w⟩

def posBlock (g : Mat m) (a : Angular m) (w : FI m → Cut m) (A B C : FI m) (x : E) :=
  ∑ r, ∑ s, slotCoeff g A B C r s *
    allPos a (w A) ((w B).diff r) ((w C).diff s) x

def freqBlock (g : Mat m) (a : Angular m) (w : FI m → Cut m) (A B C : FI m) (p : E × E) :=
  undivided a (w A) (w B) (w C) p * (pairedCoeff g A B C (toCov p.2) (toCov (third p)) : ℂ)

variable [NeZero m]

lemma match_block (g : Mat m) (a : Angular m) (w : FI m → Cut m) (A B C : FI m) :
    Matched (posBlock g a w A B C) (freqBlock g a w A B C) := by
  have h := Matched.sums fun r => Matched.sums fun s =>
    (match_scalar a (w A) ((w B).diff r) ((w C).diff s)).scale (slotCoeff g A B C r s)
  have he : freqBlock g a w A B C = fun p => ∑ r, ∑ s, (slotCoeff g A B C r s : ℂ) *
      allFreq a (w A) ((w B).diff r) ((w C).diff s) p := by
    funext p
    simp only [freqBlock, pairedCoeff_eq, Complex.ofReal_sum, Complex.ofReal_mul,
      mul_sum, toCov, allFreq_eq]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
  rw [he]
  exact h

omit [NeZero m] in
lemma posBlock_sum (g : Mat m) (a : Angular m) (w : FI m → Cut m)
    (hs : ∀ i j, (w (i,j)).sch = (w (j,i)).sch) (x : E) :
    cubicDensity (fun _ => g) a w x = ∑ A, ∑ B, ∑ C, posBlock g a w A B C x := by
  have hw : ∀ i j, w (i,j) = w (j,i) := by
    intro i j
    have hf : (w (i,j)).fn = (w (j,i)).fn := funext fun y =>
      Complex.ofReal_inj.mp (congrArg (fun f => f y) (hs i j))
    generalize w (i,j) = u, w (j,i) = v at *
    cases u; cases v
    congr
  have h₁ : IsSymmM (Avalue a w x) := fun i j => by simp only [Avalue, hw i j]
  have h₂ : IsSymmM (wAt w x) := fun i j => by simp only [wAt, hw i j]
  have h₃ : ∀ r, IsSymmM (gradAt w x r) := fun r i j => by simp only [gradAt, hw i j]
  have h₄ : ∀ r, IsSymmM (Agrad a w x r) := fun r i j => by simp only [Agrad, hw i j]
  rw [raw_density _ a w, two_mul]
  conv_lhs =>
    rhs; lhs
    rw [dCform_comm]
  rw [expansion _ _ _ _ h₁ h₃ h₃, expansion _ _ _ _ h₂ h₄ h₃, expansion _ _ _ _ h₂ h₃ h₄]
  simp only [← sum_add_distrib, posBlock]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  simp only [wAt, gradAt, Agrad, Avalue, Prod.mk.eta, allPos, onePos]
  ring

theorem match_cubic (g : Mat m) (a : Angular m) (w : FI m → Cut m)
    (hs : ∀ i j, (w (i,j)).sch = (w (j,i)).sch) :
    (cubic (fun _ => g) a w : ℂ) =
      ∑ A, ∑ B, ∑ C, ∫ p, freqBlock g a w A B C p := by
  have h := fun A B C => match_block g a w A B C
  have j := fun A B => Matched.sums (h A B)
  have k := fun A => Matched.sums (j A)
  unfold cubic
  rw [funext (posBlock_sum g a w hs), (Matched.sums k).eq, integral_finsetSum _ (fun A _ => (k A).freq)]
  refine sum_congr rfl fun A _ => ?_
  rw [integral_finsetSum _ (fun B _ => (j A B).freq)]
  exact sum_congr rfl fun B _ => integral_finsetSum _ (fun C _ => (h A B C).freq)

end VacuumTransport.FlatCubic
end
