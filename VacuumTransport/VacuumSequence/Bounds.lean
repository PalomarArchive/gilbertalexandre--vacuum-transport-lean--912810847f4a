module

public import VacuumTransport.VacuumSequence.Local

/-!
# Local bounds for the vacuum sequence

A smooth coefficient of the metric is bounded on the entire convergent family over a
compact chart set. A coefficient that vanishes at the limit is uniformly small there.
Multiplication by up to three derivatives of the metric then preserves smallness in L¹.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

/-- The point at infinity records the limit of a sequence. -/
abbrev Idx := OnePoint ℕ

abbrev limIdx : Idx := OnePoint.infty

lemma tendsto_idx : Tendsto (fun k : ℕ => (k : Idx)) atTop (𝓝 limIdx) := by
  simpa [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    using (OnePoint.tendsto_coe_infty (X := ℕ))

lemma sup_bound {K : Set (Rm m)} (hK : IsCompact K) {f : Idx → Rm m → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, x ∈ K → |f k x| ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_univ (X := Idx)).prod hK).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|C|, abs_nonneg _, fun k x hx => ?_⟩
  simpa only [Real.norm_eq_abs, Function.uncurry_apply_pair] using
    (hC (k, x) ⟨Set.mem_univ _, hx⟩).trans (le_abs_self C)

lemma sup_small {K : Set (Rm m)} (hK : IsCompact K) {f : Idx → Rm m → ℝ}
    (hf : Continuous (Function.uncurry f)) (h0 : ∀ x, f limIdx x = 0) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ k, 0 ≤ δ k) ∧
      ∀ k : ℕ, ∀ x ∈ K, |f k x| ≤ δ k := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : C(Idx × K, ℝ) := ⟨fun p => f p.1 p.2,
    hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hz : F.curry limIdx = 0 := ContinuousMap.ext fun x => h0 x
  refine ⟨fun k => ‖F.curry k‖, ?_, fun k => norm_nonneg _, fun k x hx => ?_⟩
  · have h := ((F.curry.continuous.tendsto _).comp tendsto_idx).norm
    rwa [hz, norm_zero] at h
  · rw [← Real.norm_eq_abs]
    exact (F.curry k).norm_coe_le_norm ⟨x,hx⟩

variable [NeZero m]

namespace Family

variable (S : Family m)

/-- Adjoin the limit metric to the approximants to work with a compact parameter space. -/
def b (j : Idx) : Rm m → LorentzMetric m := j.elim S.g S.G

lemma b_coe (k : ℕ) : S.b k = S.G k := rfl

lemma b_lim : S.b limIdx = S.g := rfl

lemma continuous_b_elem (i j : Fin m) :
    Continuous fun t : Idx × Rm m => (S.b t.1 t.2).mat i j := by
  let F : ℕ → C(Rm m, ℝ) := fun k => ⟨fun x => (S.G k x).mat i j, (S.smooth_G k i j).continuous⟩
  let f : C(Rm m, ℝ) := ⟨fun x => (S.g x).mat i j, (S.smooth_g i j).continuous⟩
  have ht : Tendsto F cofinite (𝓝 f) := by
    rw [Nat.cofinite_eq_atTop, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    exact S.local_uniform i j
  let F' := OnePoint.continuousMapMkDiscrete F f ht
  have he : (fun t : Idx × Rm m => (S.b t.1 t.2).mat i j) =
      fun t : Idx × Rm m => F' t.1 t.2 := by
    funext t
    rcases t with ⟨t,x⟩
    cases t <;> rfl
  rw [he]
  exact (F'.continuous.comp continuous_fst).eval continuous_snd

lemma continuous_b :
    Continuous fun t : Idx × Rm m => (S.b t.1 t.2).mat :=
  continuous_matrix S.continuous_b_elem

lemma continuous_det_b : Continuous fun t : Idx × Rm m => (S.b t.1 t.2).mat.det :=
  S.continuous_b.matrix_det

lemma continuous_j_b : Continuous fun t : Idx × Rm m => (S.b t.1 t.2).jb := by
  simp only [LorentzMetric.jb_eq_sqrt]
  exact S.continuous_det_b.abs.sqrt

lemma continuous_inv_b : Continuous fun t : Idx × Rm m => (S.b t.1 t.2).inv := by
  simp only [← mat_inv_eq]
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (S.continuous_det_b.inv₀ fun t => (S.b _ _).det_mat_neg.ne).smul
    S.continuous_b.matrix_adjugate

lemma continuous_g : Continuous fun x => (S.g x).mat := continuous_matrix fun i j =>
  (S.smooth_g i j).continuous

lemma continuous_g_inv : Continuous fun x => (S.g x).inv := S.continuous_inv_b.curry_right
  (x := limIdx)

lemma continuous_g_j : Continuous fun x => (S.g x).jb := S.continuous_j_b.curry_right
  (x := limIdx)

def weight (k : ℕ) (x : Rm m) := 1 + arrAbs (S.Y k x)

lemma weight_ge (k : ℕ) (x : Rm m) : 1 ≤ S.weight k x :=
  le_add_of_nonneg_right (arrAbs_nonneg _)

lemma weight_pos (k : ℕ) (x : Rm m) : 0 < S.weight k x :=
  zero_lt_one.trans_le (S.weight_ge _ _)

lemma weight_cont (k : ℕ) : Continuous (S.weight k) := by
  unfold weight arrAbs
  exact continuous_const.add (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (S.smooth_Y k a i j).continuous.abs)

lemma integrable_weight {K : Set (Rm m)} (hK : IsCompact K) (k d : ℕ) :
    IntegrableOn (fun x => S.weight k x ^ d) K :=
  ((S.weight_cont k).pow d).continuousOn.integrableOn_compact hK

/-- Pointwise control of degree `d` in first derivatives on a fixed compact set. -/
def Bound (K : Set (Rm m)) (d : ℕ) (f : ℕ → Rm m → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ x ∈ K, |f k x| ≤ C * S.weight k x ^ d

/-- As above, with a constant that tends to zero. -/
def Small (K : Set (Rm m)) (d : ℕ) (f : ℕ → Rm m → ℝ) : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ k, 0 ≤ δ k) ∧
    ∀ k, ∀ x ∈ K, |f k x| ≤ δ k * S.weight k x ^ d

lemma bound_of_joint {K : Set (Rm m)} (hK : IsCompact K) {f : Idx → Rm m → ℝ}
    (hf : Continuous (Function.uncurry f)) : S.Bound K 0 (fun k x => f k x) := by
  simpa only [Bound, pow_zero, mul_one] using
    (show ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ x ∈ K, |f k x| ≤ C from by
      obtain ⟨C,hC,h⟩ := sup_bound hK hf
      exact ⟨C,hC,fun k => h k⟩)

lemma bound_fixed {K : Set (Rm m)} (hK : IsCompact K) {f : Rm m → ℝ} (hf : Continuous f) :
    S.Bound K 0 (fun _ => f) :=
  S.bound_of_joint hK (f := fun _ => f) (hf.comp continuous_snd)

lemma small_of_joint {K : Set (Rm m)} (hK : IsCompact K) {f : Idx → Rm m → ℝ}
    (hf : Continuous (Function.uncurry f)) (h0 : ∀ x, f limIdx x = 0) :
    S.Small K 0 (fun k x => f k x) := by
  simpa only [Small, pow_zero, mul_one] using sup_small hK hf h0

lemma bound_H {K : Set (Rm m)} (hK : IsCompact K) (i j : Fin m) :
    S.Bound K 0 (fun k x => S.H k (coord m x) i j) := by
  simp only [H, Pi.sub_apply, Matrix.sub_apply, chart_pull]
  exact S.bound_of_joint hK (f := fun k x => (S.b k x).mat i j - (S.g x).mat i j)
    ((S.continuous_b_elem i j).sub ((S.smooth_g i j).continuous.comp continuous_snd))

lemma small_H {K : Set (Rm m)} (hK : IsCompact K) (i j : Fin m) :
    S.Small K 0 (fun k x => S.H k (coord m x) i j) := by
  simp only [H, Pi.sub_apply, Matrix.sub_apply, chart_pull]
  exact S.small_of_joint hK (f := fun k x => (S.b k x).mat i j - (S.g x).mat i j)
    ((S.continuous_b_elem i j).sub ((S.smooth_g i j).continuous.comp continuous_snd))
    (by simp [b_lim])

lemma bound_Y (K : Set (Rm m)) (a i j : Fin m) :
    S.Bound K 1 (fun k x => S.Y k x a i j) := by
  refine ⟨1,zero_le_one,fun k x _ => ?_⟩
  rw [one_mul, pow_one]
  have h : |S.Y k x a i j| ≤ matAbs (S.Y k x a) :=
    (Finset.single_le_sum (s := Finset.univ) (f := fun l => |S.Y k x a i l|)
      (fun l _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (s := Finset.univ) (f := fun r => ∑ l, |S.Y k x a r l|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  exact h.trans ((matAbs_le_arrAbs _ a).trans (le_add_of_nonneg_left zero_le_one))

variable {S} {K : Set (Rm m)} {d e : ℕ} {u v : ℕ → Rm m → ℝ}

lemma Bound.up (h : S.Bound K d u) (hle : d ≤ e) : S.Bound K e u := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun k x hx => (h k x hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (S.weight_ge k x) hle) hC)⟩

lemma Small.up (h : S.Small K d u) (hle : d ≤ e) : S.Small K e u := by
  obtain ⟨δ,hδ,h0,h⟩ := h
  exact ⟨δ,hδ,h0,fun k x hx => (h k x hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (S.weight_ge k x) hle) (h0 _))⟩

lemma Bound.add (h : S.Bound K d u) (h' : S.Bound K d v) :
    S.Bound K d (fun k x => u k x + v k x) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hB,h'⟩ := h'
  refine ⟨C+B,add_nonneg hC hB,fun k x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h k x hx) (h' k x hx))

lemma Small.add (h : S.Small K d u) (h' : S.Small K d v) :
    S.Small K d (fun k x => u k x + v k x) := by
  obtain ⟨δ,hδ,h0,h⟩ := h
  obtain ⟨γ,hγ,g0,h'⟩ := h'
  refine ⟨fun k => δ k + γ k,by simpa using hδ.add hγ,
    fun k => add_nonneg (h0 k) (g0 k),fun k x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h k x hx) (h' k x hx))

lemma Bound.mul (h : S.Bound K d u) (h' : S.Bound K e v) :
    S.Bound K (d + e) (fun k x => u k x * v k x) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hB,h'⟩ := h'
  refine ⟨C*B,mul_nonneg hC hB,fun k x hx => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm C]
  exact mul_le_mul (h k x hx) (h' k x hx) (abs_nonneg _) ((abs_nonneg _).trans (h k x hx))

lemma Small.mul (h : S.Small K d u) (h' : S.Bound K e v) :
    S.Small K (d + e) (fun k x => u k x * v k x) := by
  obtain ⟨δ,hδ,h0,h⟩ := h
  obtain ⟨B,hB,h'⟩ := h'
  refine ⟨fun k => δ k * B,by simpa using hδ.mul_const B,
    fun k => mul_nonneg (h0 k) hB,fun k x hx => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm (δ k)]
  exact mul_le_mul (h k x hx) (h' k x hx) (abs_nonneg _) ((abs_nonneg _).trans (h k x hx))

lemma Bound.mul_small (h : S.Bound K d u) (h' : S.Small K e v) :
    S.Small K (d + e) (fun k x => u k x * v k x) := by
  simpa only [Nat.add_comm e, mul_comm (v _ _)] using h'.mul h

lemma Bound.sum {ι : Type*} [Fintype ι] {f : ι → ℕ → Rm m → ℝ}
    (h : ∀ i, S.Bound K d (f i)) : S.Bound K d (fun k x => ∑ i, f i k x) := by
  choose C hC h using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i,fun k x hx => ?_⟩
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i k x hx)

lemma Small.sum {ι : Type*} [Fintype ι] {f : ι → ℕ → Rm m → ℝ}
    (h : ∀ i, S.Small K d (f i)) : S.Small K d (fun k x => ∑ i, f i k x) := by
  choose δ hδ h0 h using h
  refine ⟨fun k => ∑ i, δ i k, ?_,fun k => Finset.sum_nonneg fun i _ => h0 i k,fun k x hx => ?_⟩
  · simpa using tendsto_finsetSum (s := Finset.univ) (fun i _ => hδ i)
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i k x hx)

lemma Small.integral_zero (h : S.Small K d u) (hle : d ≤ 3) (hK : IsCompact K)
    (hu : ∀ k, Continuous (u k)) (hs : ∀ k, ∀ x ∉ K, u k x = 0) :
    Tendsto (fun k => ∫ x, u k x) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,h0,h⟩ := h.up hle
  obtain ⟨M,hM⟩ := S.gradient K hK
  refine squeeze_zero_norm (fun k => ?_) (by simpa using hδ.mul_const M)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hs k)]
  have hint := (hu k).norm.continuousOn.integrableOn_compact (μ := volume) hK
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x in K, δ k * S.weight k x ^ 3 := by
      refine setIntegral_mono_on hint ((S.integrable_weight hK k 3).const_mul _)
        hK.measurableSet fun x hx => ?_
      rw [Real.norm_eq_abs]
      exact h k x hx
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hM k) (h0 k)

lemma Bound.integral_bound (h : S.Bound K d u) (hle : d ≤ 3) (hK : IsCompact K)
    (hu : ∀ k, Continuous (u k)) (hs : ∀ k, ∀ x ∉ K, u k x = 0) :
    ∃ M : ℝ, ∀ k, (∫ x, u k x) ≤ M := by
  obtain ⟨C,hC,h⟩ := h.up hle
  obtain ⟨M,hM⟩ := S.gradient K hK
  refine ⟨C * M, fun k => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hs k)]
  calc
    _ ≤ ∫ x in K, C * S.weight k x ^ 3 :=
      setIntegral_mono_on ((hu k).continuousOn.integrableOn_compact hK)
        ((S.integrable_weight hK k 3).const_mul _) hK.measurableSet fun x hx =>
          (le_abs_self _).trans (h k x hx)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hM k) hC

lemma Bound.sq (h : S.Bound K d u) : S.Bound K (d+d) (fun k x => u k x ^ 2) := by
  simpa only [pow_two] using h.mul h

end Family

end VacuumTransport.Microlocal.VacuumSequence
