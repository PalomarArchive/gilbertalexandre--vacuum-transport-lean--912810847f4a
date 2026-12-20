module

public import VacuumTransport.HarmonicAnalysis.AngularFourierLimits

/-!
# Preservation of a lower bound under angular extraction

The ordered limit retains a fixed positive obstruction to cubic convergence. First
pass to the field limit at each gap, then remove the gap error.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace VacuumTransport
open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

namespace AngularNExtraction
variable {ι : Type*} [Fintype ι] {D : SepBands m} {u : ℕ → ι → L3Field m}
  {I : Filter ℕ} {G : Filter ℤ} (X : AngularNExtraction D u I G)

/-- The contracted inner limit at a fixed gap. -/
def fixed (K : ℤ) (Ψ : ι → ι → ι → AngularN m) : ℂ :=
  ∑ A, ∑ B, ∑ C, X.inner K A B C (Ψ A B C).embed

/-- The contraction after the second limit. -/
def pairing (Ψ : ι → ι → ι → AngularN m) : ℂ :=
  ∑ A, ∑ B, ∑ C, X.outer A B C (Ψ A B C).embed

theorem fixed_limit (K : ℤ) (Ψ : ι → ι → ι → AngularN m) :
    Tendsto (fun i => ∑ A, ∑ B, ∑ C,
      D.finiteAction K (Ψ A B C) (u i A) (u i B) (u i C)) I (𝓝 (X.fixed K Ψ)) :=
  tendsto_finsetSum _ fun A _ => tendsto_finsetSum _ fun B _ =>
    tendsto_finsetSum _ fun C _ => X.finite_first K A B C _

theorem pairing_limit (Ψ : ι → ι → ι → AngularN m) :
    Tendsto (fun K => X.fixed K Ψ) G (𝓝 (X.pairing Ψ)) :=
  tendsto_finsetSum _ fun A _ => tendsto_finsetSum _ fun B _ =>
    tendsto_finsetSum _ fun C _ => X.second A B C _

/-- The factor of `I` in (BA1) has modulus one. The estimates are uniform
in the gap and use the small remainder only after fixing the gap. -/
theorem lower_bound [I.NeBot] [G.NeBot] (hI : I ≤ atTop) (hG : G ≤ atTop)
    (Ψ : ι → ι → ι → AngularN m) {J : ℕ → ℂ} {R ε : ℝ}
    (hBA : ∀ K : ℤ, 8 ≤ K → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      ‖J i - Complex.I * ∑ A, ∑ B, ∑ C,
        D.finiteAction K (Ψ A B C) (u i A) (u i B) (u i C)‖ ≤ R * (2:ℝ)^(-K) + δ)
    (hl : ∀ᶠ i in I, ε ≤ ‖J i‖) :
    (∀ K : ℤ, 8 ≤ K → ε - R * (2:ℝ)^(-K) ≤ ‖X.fixed K Ψ‖) ∧ ε ≤ ‖X.pairing Ψ‖ := by
  have h (K : ℤ) (hK : 8 ≤ K) : ε - R * (2:ℝ)^(-K) ≤ ‖X.fixed K Ψ‖ := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    refine ge_of_tendsto (((X.fixed_limit K Ψ).norm).add_const δ) ?_
    filter_upwards [hl,(hBA K hK δ hδ).filter_mono hI] with i hi he
    let z := ∑ A, ∑ B, ∑ C, D.finiteAction K (Ψ A B C) (u i A) (u i B) (u i C)
    have ht := norm_add_le (J i - Complex.I * z) (Complex.I * z)
    rw [sub_add_cancel,norm_mul,Complex.norm_I,one_mul] at ht
    change ‖J i - Complex.I * z‖ ≤ _ at he
    change _ ≤ ‖z‖ + δ
    linarith
  have ht := ((two_zpow_neg_tendsto_zero.mono_left hG).const_mul R).const_sub ε
  rw [mul_zero,sub_zero] at ht
  exact ⟨h,le_of_tendsto_of_tendsto ht (X.pairing_limit Ψ).norm
    (((eventually_ge_atTop 8).filter_mono hG).mono h)⟩

end AngularNExtraction

variable {ι : Type*} [Fintype ι] {D : SepBands m} {u : ℕ → ι → L3Field m}

/-- Failure of cubic convergence produces a positive lower bound on a
two-direction distribution, along a common pair of ordinary subsequences. -/
theorem angular_obstruction {M : ℝ} (hu : ∀ i A, ‖u i A‖ ≤ M)
    (Ψ : ι → ι → ι → AngularN m) {J : ℕ → ℂ} {R : ℝ}
    (hBA : ∀ K : ℤ, 8 ≤ K → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      ‖J i - Complex.I * ∑ A, ∑ B, ∑ C,
        D.finiteAction K (Ψ A B C) (u i A) (u i B) (u i C)‖ ≤ R * (2:ℝ)^(-K) + δ)
    (hf : ¬ Tendsto J atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (κ : ℕ → ℤ), StrictMono σ ∧ StrictMono κ ∧
      (∀ n, 8 ≤ κ n) ∧ Tendsto κ atTop atTop ∧
      ∃ X : AngularNExtraction D u (map σ atTop) (map κ atTop), ∃ ε : ℝ, 0 < ε ∧
        (∀ n, ε ≤ ‖J (σ n)‖) ∧ (∀ K : ℤ, 8 ≤ K → ε - R * (2:ℝ)^(-K) ≤ ‖X.fixed K Ψ‖) ∧
        ε ≤ ‖X.pairing Ψ‖ := by
  obtain ⟨s,hs,ht⟩ := not_tendsto_iff_exists_frequently_notMem.mp hf
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
  have hf' : ∃ᶠ n in atTop, ε ≤ ‖J n‖ :=
    ht.mono fun i hi => le_of_not_gt fun h => hi (he (mem_ball_zero_iff.mpr h))
  obtain ⟨τ,hτ,hu'⟩ := extraction_of_frequently_atTop hf'
  obtain ⟨φ,ψ,hφ,hψ,⟨X⟩⟩ := finite_angular_subsequences D hu τ (fun n => (n:ℤ) + 8)
  let κ (n : ℕ) : ℤ := (ψ n : ℤ) + 8
  have hk : Tendsto κ atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop b.toNat)] with n hn
    unfold κ
    omega
  refine ⟨τ ∘ φ,κ,hτ.comp hφ,fun i j hij => ?_,fun n => ?_,hk,X,ε,hε,
    fun n => hu' (φ n),?_⟩
  · exact add_lt_add_left (by exact_mod_cast hψ hij) _
  · unfold κ
    omega
  · refine X.lower_bound ((hτ.comp hφ).tendsto_atTop) hk Ψ hBA ?_
    exact eventually_map.mpr (Eventually.of_forall fun n => hu' (φ n))

end VacuumTransport
