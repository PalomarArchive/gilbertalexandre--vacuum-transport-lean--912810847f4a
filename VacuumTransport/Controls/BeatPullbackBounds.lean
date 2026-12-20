module

public import VacuumTransport.Controls.BeatPullback

/-!
# Uniform pointwise bounds for the dyadic pullbacks

The integer index records the power of the angular wavenumber. Each
spatial derivative increases this index by one. The rules below keep
the constants independent of the frequency, including for products
with a fixed smooth cutoff.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap
open Microlocal Microlocal.VacuumSequence

local notation "E" => Rm 4


abbrev Sequence := ℕ → E → ℝ

variable {d e : ℤ} {f g : Sequence} {k : ℕ}

def Uniform (d : ℤ) (f : Sequence) : Prop :=
  (∀ j, Smooth (f j)) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, |f j x| ≤ M * N j ^ d

lemma Uniform.weaken (hf : Uniform d f) (h : d ≤ e) : Uniform e f := by
  obtain ⟨hs,M,hM,hb⟩ := hf
  exact ⟨hs,M,hM,fun j x => (hb j x).trans
    (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (N_lower j) h) hM)⟩

lemma Uniform.add (hf : Uniform d f) (hg : Uniform d g) : Uniform d (fun j x => f j x + g j x) := by
  obtain ⟨hs,M,hM,hb⟩ := hf
  obtain ⟨ht,L,hL,hc⟩ := hg
  refine ⟨fun j => (hs j).add (ht j),M + L,add_nonneg hM hL,fun j x => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hb j x) (hc j x))

lemma Uniform.mul (hf : Uniform d f) (hg : Uniform e g) :
    Uniform (d+e) (fun j x => f j x * g j x) := by
  obtain ⟨hs,M,hM,hb⟩ := hf
  obtain ⟨ht,L,hL,hc⟩ := hg
  refine ⟨fun j => (hs j).mul (ht j),M * L,mul_nonneg hM hL,fun j x => ?_⟩
  rw [abs_mul,zpow_add₀ (N_pos j).ne',mul_mul_mul_comm]
  exact mul_le_mul (hb j x) (hc j x) (abs_nonneg _) ((abs_nonneg _).trans (hb j x))

def Jet (d : ℤ) (f : Sequence) : ℕ → Prop
  | 0 => Uniform d f
  | k+1 => Uniform d f ∧ ∀ a : Fin 4, Jet (d+1) (fun j => D a (f j)) k

lemma Jet.uniform (hf : Jet d f k) : Uniform d f := by
  cases k with
  | zero => exact hf
  | succ k => exact hf.1

lemma Jet.diff (hf : Jet d f (k+1)) (a : Fin 4) :
    Jet (d+1) (fun j => D a (f j)) k := hf.2 a

lemma D_add {f g : E → ℝ} (hf : Smooth f) (hg : Smooth g) (a : Fin 4) :
    D a (fun x => f x + g x) = fun x => D a f x + D a g x := by
  funext x
  rw [D,((hf.differentiable (by simp) x).hasFDerivAt.fun_add
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

lemma Jet.weaken (hf : Jet d f k) (h : d ≤ e) : Jet e f k := by
  induction k generalizing d e f with
  | zero => exact hf.uniform.weaken h
  | succ k ih => exact ⟨hf.uniform.weaken h,fun a => ih (hf.diff a) (by omega)⟩

lemma Jet.add (hf : Jet d f k) (hg : Jet d g k) :
    Jet d (fun j x => f j x + g j x) k := by
  induction k generalizing d f g with
  | zero => exact hf.uniform.add hg.uniform
  | succ k ih =>
    refine ⟨hf.uniform.add hg.uniform,fun a => ?_⟩
    simp only [D_add (hf.uniform.1 _) (hg.uniform.1 _)]
    exact ih (hf.diff a) (hg.diff a)

lemma Jet.drop (hf : Jet d f (k+1)) : Jet d f k := by
  induction k generalizing d f with
  | zero => exact hf.uniform
  | succ k ih => exact ⟨hf.uniform,fun a => ih (hf.diff a)⟩

lemma Jet.mul (hf : Jet d f k) (hg : Jet e g k) :
    Jet (d+e) (fun j x => f j x * g j x) k := by
  induction k generalizing d e f g with
  | zero => exact hf.uniform.mul hg.uniform
  | succ k ih =>
    refine ⟨hf.uniform.mul hg.uniform,fun a => ?_⟩
    have hc : (fun j => D a (fun x => f j x * g j x)) =
        fun j x => D a (f j) x * g j x + f j x * D a (g j) x :=
      funext fun j => funext fun x => D_mul (hf.uniform.1 _) (hg.uniform.1 _) _ _
    rw [hc]
    exact ((ih (hf.diff a) (Jet.drop hg)).weaken (by omega)).add
      ((ih (Jet.drop hf) (hg.diff a)).weaken (by omega))

lemma jet_space_const (h : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ j, |h j| ≤ M * N j ^ d) : Jet d (fun j _ => h j) k := by
  have hu : Uniform d (fun j _ => h j) :=
    ⟨fun _ => contDiff_const,M,hM,fun j _ => hb j⟩
  induction k generalizing d h M with
  | zero => exact hu
  | succ k ih =>
    refine ⟨hu,fun a => ?_⟩
    rw [show (fun j => D a (fun _ => h j)) = fun _ _ => (0:ℝ) by
      funext j x
      simp [D]]
    exact ih (fun _ => 0) 0 le_rfl (by simp)
      ⟨fun _ => contDiff_const,0,le_rfl,by simp⟩

lemma jet_N (d : ℤ) (k : ℕ) : Jet d (fun j _ => N j ^ d) k :=
  jet_space_const _ 1 zero_le_one fun j => by
    rw [abs_of_pos (zpow_pos (N_pos _) _),one_mul]

lemma jet_const (c : ℝ) (k : ℕ) : Jet 0 (fun _ _ => c) k :=
  jet_space_const _ |c| (abs_nonneg _) fun _ => by simp

lemma uniform_cut (χ : Cut 4) : Uniform 0 (fun _ => χ.fn) := by
    obtain ⟨M,hM⟩ := χ.compact.exists_bound_of_continuous χ.smooth.continuous
    exact ⟨fun _ => χ.smooth,M,(norm_nonneg _).trans (hM 0),fun _ x => by
      simpa [Real.norm_eq_abs] using hM x⟩

lemma jet_cut (χ : Cut 4) (k : ℕ) : Jet 0 (fun _ => χ.fn) k := by
  induction k generalizing χ with
  | zero => exact uniform_cut χ
  | succ k ih => exact ⟨uniform_cut χ,fun a => (ih (χ.diff a)).weaken (by decide)⟩

lemma D_phase (a : Fin 4) (j : ℕ) (v x : E) : D a (phase j v) x = N j * v a := by
  have he := ((hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_const v x)).const_mul (N j)
  simp only [id_eq] at he
  unfold D phase
  rw [he.fderiv]
  simp [fderivInnerCLM_apply,ev,EuclideanSpace.inner_single_left]

lemma D_sin (a : Fin 4) (j : ℕ) (v x : E) :
    D a (fun z => Real.sin (phase j v z)) x = Real.cos (phase j v x) * (N j * v a) := by
  rw [D,((smooth_phase j v).differentiable (by simp) x).hasFDerivAt.sin.fderiv,
    _root_.smul_apply,smul_eq_mul,← D_phase]
  rfl

lemma D_cos (a : Fin 4) (j : ℕ) (v x : E) :
    D a (fun z => Real.cos (phase j v z)) x = Real.sin (phase j v x) * (N j * (-v a)) := by
  rw [D,((smooth_phase j v).differentiable (by simp) x).hasFDerivAt.cos.fderiv,
    _root_.smul_apply,smul_eq_mul,mul_neg,← D_phase]
  rw [neg_mul,mul_neg]
  rfl

lemma jet_frequency (c : ℝ) (k : ℕ) : Jet 1 (fun j _ => N j * c) k := by
  simpa only [zpow_one,add_zero] using (jet_N 1 k).mul (jet_const c k)

lemma jet_trig (v : E) (k : ℕ) :
    Jet 0 (fun j x => Real.sin (phase j v x)) k ∧
    Jet 0 (fun j x => Real.cos (phase j v x)) k := by
  have hs : Uniform 0 (fun j x => Real.sin (phase j v x)) :=
    ⟨fun j => (smooth_phase j _).sin,1,zero_le_one,fun j x => by
      simpa using Real.abs_sin_le_one (phase j v x)⟩
  have hc : Uniform 0 (fun j x => Real.cos (phase j v x)) :=
    ⟨fun j => (smooth_phase j _).cos,1,zero_le_one,fun j x => by
      simpa using Real.abs_cos_le_one (phase j v x)⟩
  induction k with
  | zero => exact ⟨hs,hc⟩
  | succ k ih =>
    refine ⟨⟨hs,fun a => ?_⟩,⟨hc,fun a => ?_⟩⟩
    · simpa only [show ∀ j, D a (fun z => Real.sin (phase j v z)) =
        fun x => Real.cos (phase j v x) * (N j * v a) from fun j => funext (D_sin a j v)]
        using (ih.2.mul (jet_frequency (v a) k))
    · simpa only [show ∀ j, D a (fun z => Real.cos (phase j v z)) =
        fun x => Real.sin (phase j v x) * (N j * (-v a)) from fun j => funext (D_cos a j v)]
        using (ih.1.mul (jet_frequency (-v a) k))

lemma jet_sines (t : ℝ) (k : ℕ) : Jet 0 (sines t) k :=
  (((jet_trig (A t) k).1).add (jet_trig B k).1).add (jet_trig (C t) k).1

lemma jet_power (k : ℕ) : Jet (-2) (fun j _ => (N j)⁻¹ ^ 2) k := by
  simpa only [zpow_neg,zpow_ofNat,inv_pow] using jet_N (-2) k

lemma jet_displacement (χ : Cut 4) (t : ℝ) (k : ℕ) :
    Jet (-2) (fun j => (displacement χ t j).fn) k :=
  ((jet_power k).mul (jet_cut χ k)).mul (jet_sines t k)

variable (χ : Cut 4) (t : ℝ) (P : FI 4)

lemma jet_derivative (a : Fin 4) (k : ℕ) :
    Jet (-1) (fun j => D a (displacement χ t j)) k :=
  (jet_displacement χ t (k+1)).diff a

lemma jet_linear (k : ℕ) : Jet (-1) (fun j => (linear (displacement χ t j) P).fn) k :=
  ((jet_const (Endpoint.axis 2 P.1) k).mul (jet_derivative χ t P.2 k)).add
    ((jet_const (Endpoint.axis 2 P.2) k).mul (jet_derivative χ t P.1 k))

lemma jet_quadratic (k : ℕ) : Jet (-2) (fun j => (quadratic (displacement χ t j) P).fn) k :=
  (jet_derivative χ t P.1 k).mul (jet_derivative χ t P.2 k)

lemma jet_difference (k : ℕ) :
    Jet (-1) (fun j => (difference (displacement χ t j) P).fn) k :=
  (jet_linear χ t P k).add ((jet_quadratic χ t P k).weaken (by decide))

lemma wave_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, ‖wave χ t j P x‖ ≤ M * (N j)⁻¹ := by
  obtain ⟨M,hM,hb⟩ := (jet_difference χ t P 0).uniform.2
  exact ⟨M,hM,fun j x => by simpa only [wave,Cut.sch_apply,Complex.norm_real,
    Real.norm_eq_abs,zpow_neg_one] using hb j x⟩

lemma D_sines (j : ℕ) (a : Fin 4) (x : E) :
    D a (sines t j) x = N j * (A t a * Real.cos (phase j (A t) x) +
      B a * Real.cos (phase j B x) + C t a * Real.cos (phase j (C t) x)) := by
  unfold sines
  rw [D_add ((smooth_phase j _).sin.add (smooth_phase j _).sin) (smooth_phase j _).sin,
    D_add (smooth_phase j _).sin (smooth_phase j _).sin]
  simp only [D_sin]
  ring

lemma D_displacement (j : ℕ) (a : Fin 4) (x : E) :
    D a (displacement χ t j) x = (N j)⁻¹ ^ 2 * D a χ x * sines t j x +
      (N j)⁻¹ * χ x * (A t a * Real.cos (phase j (A t) x) +
      B a * Real.cos (phase j B x) + C t a * Real.cos (phase j (C t) x)) := by
  change D a (fun z => (N j)⁻¹ ^ 2 * χ z * sines t j z) x = _
  rw [D_mul (contDiff_const.mul χ.smooth) (smooth_sines t j),
    D_mul contDiff_const χ.smooth,D_sines]
  rw [show D a (fun _ => (N j)⁻¹ ^ 2) x = 0 by simp [D]]
  have hj := (N_pos j).ne'
  field_simp
  ring

lemma error_eq (j : ℕ) (x : E) :
    difference (displacement χ t j) P x - main χ t j P x =
      (N j)⁻¹ ^ 2 * linear χ P x * sines t j x + quadratic (displacement χ t j) P x := by
  change linear (displacement χ t j) P x + _ - _ = _
  simp only [linear,main,tones,polar,D_displacement]
  ring

lemma jet_error (k : ℕ) : Jet (-2)
    (fun j x => difference (displacement χ t j) P x - main χ t j P x) k := by
  simp only [error_eq]
  exact (((jet_power k).mul (jet_cut (linear χ P) k)).mul (jet_sines t k)).add
    (jet_quadratic χ t P k)

end VacuumTransport.Beats.Exchange
