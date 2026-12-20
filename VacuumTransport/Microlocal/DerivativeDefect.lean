module

public import VacuumTransport.Microlocal.PrincipalCalculus

/-!
# Order-zero testing of derivative pairs

The same cross defect controls all first derivatives of the original
waves. Low-order terms disappear when the undifferentiated inputs
tend strongly to zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Microlocal

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap ComplexConjugate

variable {m : ℕ}

local notation "E" => Rm m


namespace CrossDefect

theorem multipliers {u v : ℕ → L2 m} {μ : Measure (Xs m)} {ρ : Xs m → ℂ}
    (D : CrossDefect u v μ ρ) {a b : E → ℂ} (ha : Continuous a) (hb : Continuous b) :
    CrossDefect (fun k => fmult (homExt a) (u k)) (fun k => fmult (homExt b) (v k)) μ
      (fun z => conj (a z.2) * b z.2 * ρ z) := by
  refine ⟨D.left.map _,D.right.map _,?_,fun ψ σ hp hk hs => ?_⟩
  · have hc : Continuous (fun z : Xs m => conj (a z.2) * b z.2) :=
      ((Complex.continuous_conj.comp ha).mul hb).comp
        (continuous_snd.subtype_val : Continuous fun z : Xs m => z.2.val)
    refine integrable_weight hc (C := supS a * supS b) (fun z => ?_) D.int
    rw [norm_mul,Complex.norm_conj]
    have hn := mem_sphere_zero_iff_norm.mp z.2.property
    exact mul_le_mul (norm_le_supS ha hn) (norm_le_supS hb hn) (norm_nonneg _) (supS_nonneg _)
  · have ht := tendsto_sf_fmult_sub ha hb hs hp hk D.left D.right
    have hl := D.lim ψ (fun n => conj (a n) * σ n * b n) hp hk
      (((Complex.continuous_conj.comp ha).mul hs).mul hb)
    rw [show (fun z : Xs m => ψ z.1 * σ z.2 * (conj (a z.2) * b z.2 * ρ z)) =
        (fun z => ψ z.1 * (conj (a z.2) * σ z.2 * b z.2) * ρ z) by funext z; ring]
    simpa only [sub_add_cancel,zero_add] using ht.add hl

variable [NeZero m] {f g : ℕ → 𝓢(Rm m,ℂ)} {μ : Measure (Xs m)} {ρ : Xs m → ℂ}

theorem derivatives (D : CrossDefect (lam ∘ f) (lam ∘ g) μ ρ) (i j : Fin m) :
    CrossDefect (fun k => (dS (f k) i).toLp 2 volume)
      (fun k => (dS (g k) j).toLp 2 volume) μ
      (fun z => (((z.2.val i) * (z.2.val j) : ℝ) : ℂ) * ρ z) := by
  have he : (fun z : Xs m => (((z.2.val i) * (z.2.val j) : ℝ) : ℂ) * ρ z) =
      (fun z => conj (rzS i z.2) * rzS j z.2 * ρ z) := by
    funext z
    simp only [rzS,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_mul]
    linear_combination ((z.2.val i : ℂ) * (z.2.val j : ℂ) * ρ z) * Complex.I_sq
  rw [he]
  simp only [dS_eq_rz_lam]
  exact D.multipliers (continuous_rzS i) (continuous_rzS j)

theorem trace [IsFiniteMeasure μ] (D : CrossDefect (lam ∘ f) (lam ∘ g) μ ρ)
    {T : L2 m →L[ℂ] L2 m} {p : Xs m → ℂ} (hT : HasPrincipalSymbol T p) :
    Tendsto (fun k => ∑ j : Fin m, inner ℂ ((dS (f k) j).toLp 2 volume)
      (T ((dS (g k) j).toLp 2 volume))) atTop (𝓝 (∫ z, p z * ρ z ∂μ)) := by
  have hsum (z : Xs m) : ∑ j : Fin m, p z *
      ((((z.2.val j) * (z.2.val j) : ℝ) : ℂ) * ρ z) = p z * ρ z := by
    have hs : ∑ j : Fin m, z.2.val j * z.2.val j = 1 := by
      have h : ∑ j, (z.2.val j) ^ 2 = ‖z.2.val‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [Real.norm_eq_abs,sq_abs]
      simpa only [mem_sphere_zero_iff_norm.mp z.2.property,sq,mul_one] using h
    rw [← Finset.mul_sum,← Finset.sum_mul,← Complex.ofReal_sum,hs,Complex.ofReal_one,one_mul]
  have hl := tendsto_finsetSum Finset.univ fun j _ => (hT (D.derivatives j j)).2
  rw [← integral_finsetSum _ (fun j _ => (hT (D.derivatives j j)).1)] at hl
  simpa only [hsum] using hl

end CrossDefect

lemma strong_weak_pair {u v : ℕ → L2 m}
    (hu : Tendsto (fun k => ‖u k‖) atTop (𝓝 0)) (hv : WeaklyNull v) :
    Tendsto (fun k => inner ℂ (u k) (v k)) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := hv.norm_le
  have ht := hu.mul_const C
  rw [zero_mul] at ht
  exact squeeze_zero_norm (fun k => (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _))) ht

end VacuumTransport.Microlocal
