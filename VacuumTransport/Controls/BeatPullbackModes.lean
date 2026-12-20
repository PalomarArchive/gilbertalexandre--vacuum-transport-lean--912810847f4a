module

public import VacuumTransport.Microlocal.PlaneWaveWitness

/-!
# Orthogonality of distinct signed frequencies

For finitely many different frequency vectors, a bounded spatial test
and a continuous angular multiplier see exactly the diagonal terms.
The result is stable under arbitrary strong square-integrable errors.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap
open Microlocal

local notation "E" => Rm 4


open scoped ComplexConjugate

namespace SquareModes

variable {ι : Type*} [Fintype ι]
variable {ψ σ : E → ℂ} {k : ℕ → ℝ} (χ : 𝓢(E, ℂ))

set_option maxHeartbeats 580000 in
lemma cross {u v : E} (huv : u ≠ v) (hv : v ≠ 0) (hk : Tendsto k atTop atTop)
    (hψ : Bdd ψ) (hσ : Continuous σ) :
    Tendsto (fun j => sf (modBump χ (k j • u)) (modBump χ (k j • v)) ψ σ)
      atTop (𝓝 0) := by
  let a := σ (‖v‖⁻¹ • v)
  let x : ℕ → L2 4 := fun j => modBump χ (k j • u)
  let y : ℕ → L2 4 := fun j => modBump χ (k j • v)
  let r : ℕ → L2 4 := fun j => fmult (homExt σ) (y j) - a • y j
  have hr : Tendsto (fun j => ‖r j‖) atTop (𝓝 0) := by
    have h := tendsto_fmult_modulated hσ hv hk (χ.toLp 2 volume)
    exact h
  have hR : Tendsto (fun j => inner ℂ (x j) (mulOp ψ (r j))) atTop (𝓝 0) := by
    have hc := hr.const_mul (‖(χ.toLp 2 : L2 4)‖ * ‖mulOp ψ‖)
    rw [mul_zero] at hc
    refine squeeze_zero_norm (fun j => (norm_inner_le_norm _ _).trans ?_) hc
    rw [mul_assoc]
    exact mul_le_mul (norm_modBump_le _ _) ((mulOp ψ).le_opNorm _) (norm_nonneg _) (norm_nonneg _)
  have hZ : Tendsto (fun j => inner ℂ (x j) (mulOp ψ (y j))) atTop (𝓝 0) := by
    simp only [x,y,inner_modBump χ _ _ hψ,← smul_sub]
    exact tendsto_integral_ewave _ (sub_ne_zero.mpr huv.symm)
      (tendsto_abs_atTop_atTop.comp hk)
  have h := (hZ.const_mul a).add hR
  rw [mul_zero,zero_add] at h
  refine h.congr fun j => ?_
  change _ + inner ℂ (x j) (mulOp ψ (fmult (homExt σ) (y j) - a • y j)) =
    sf (x j) (y j) ψ σ
  rw [map_sub,map_smul,inner_sub_right,inner_smul_right,sf]
  ring

def bundle (k : ℕ → ℝ) (w : ι → E) (a : ι → ℂ) (j : ℕ) : L2 4 :=
  ∑ i, a i • modBump χ (k j • w i)

lemma bound (k : ℕ → ℝ) (w : ι → E) (a : ι → ℂ) :
    ∃ L, ∀ j, ‖bundle χ k w a j‖ ≤ L := by
  refine ⟨∑ i, ‖a i‖ * ‖(χ.toLp 2 : L2 4)‖,fun j => (norm_sum_le _ _).trans ?_⟩
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_modBump_le χ _) (norm_nonneg _)

lemma pair_limit {w : ι → E} (hw : Function.Injective w) (hn : ∀ i, w i ≠ 0)
    (hk : Tendsto k atTop atTop) (hψ : Bdd ψ) (hσ : Continuous σ) (a b : ι → ℂ) :
    Tendsto (fun j => sf (bundle χ k w a j) (bundle χ k w b j) ψ σ) atTop
      (𝓝 (∑ i, conj (a i) * b i * (σ (‖w i‖⁻¹ • w i) * bumpMass χ ψ))) := by
  classical
  have h (i l : ι) : Tendsto
      (fun j => sf (modBump χ (k j • w i)) (modBump χ (k j • w l)) ψ σ)
      atTop (𝓝 (if l = i then σ (‖w i‖⁻¹ • w i) * bumpMass χ ψ else 0)) := by
    by_cases he : l = i
    · subst l
      simpa using tendsto_sf_modBump hσ hψ (hn i) hk χ 1 (s' := 1) (Or.inl rfl)
    rw [ite_eq_right he]
    exact cross χ (hw.ne (Ne.symm he)) (hn l) hk hψ hσ
  have hs := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun l _ => (h i l).const_mul (conj (a i) * b l)
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hs
  refine hs.congr fun j => ?_
  simp only [sf,bundle,map_sum,sum_inner,inner_sum,map_smul,inner_smul_left,
    inner_smul_right,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem defect {w : ι → E} (hw : Function.Injective w) (hn : ∀ i, w i ≠ 0)
    (hk : Tendsto k atTop atTop) (hψ : Bdd ψ) (hσ : Continuous σ) {a b : ι → ℂ}
    {X Y : ℕ → L2 4} (hx : AsymEq X (bundle χ k w a)) (hy : AsymEq Y (bundle χ k w b)) :
    Tendsto (fun j => sf (X j) (Y j) ψ σ) atTop
      (𝓝 (∑ i, conj (a i) * b i * (σ (‖w i‖⁻¹ • w i) * bumpMass χ ψ))) := by
  obtain ⟨L,hL⟩ := bound χ k w a
  obtain ⟨M,hM⟩ := bound χ k w b
  have hs := tendsto_sf_sub_of_asymEq hx hy
    (fun j => (hL j).trans (le_max_left L M))
    (fun j => (hM j).trans (le_max_right L M)) hψ hσ
  simpa only [zero_add,sub_add_cancel] using hs.add (pair_limit χ hw hn hk hψ hσ a b)

end SquareModes

end VacuumTransport.Beats.Exchange
