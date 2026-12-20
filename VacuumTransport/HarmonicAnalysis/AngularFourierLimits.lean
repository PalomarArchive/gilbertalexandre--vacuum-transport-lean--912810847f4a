module

public import VacuumTransport.HarmonicAnalysis.AngularSequential
public import VacuumTransport.HarmonicAnalysis.TransferUniform

/-!
# Finite-order angular Fourier limits

Both ordinary subsequences can realize the same limit as a prescribed pair of
ultrafilters. For Schwartz inputs the functionals are limits of integrable Fourier
densities. They ignore all choices of extension off the spheres.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace VacuumTransport
open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

open Microlocal
variable {ι : Type*} {D : SepBands m} {u : ℕ → ι → L3Field m} {I : Filter ℕ} {G : Filter ℤ}

lemma SepBands.finiteTriSymbol (D : SepBands m) (K : ℤ) (Ψ : AngularN m) :
    ∃ A, TriSymbol (D.finiteSymbol K Ψ) A :=
  ((sepAngular_bound_finite D.dim D.lowCS D.bandCS
    D.lowSupport D.bandSupport Ψ.regular).choose_spec.2 K).1

theorem SepBands.finiteAction_congr (D : SepBands m) (K : ℤ) {Ψ Φ : AngularN m}
    (h : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → Ψ.val x y = Φ.val x y) :
    D.finiteAction K Ψ = D.finiteAction K Φ := by
  have htest : angularTest Ψ.val = angularTest Φ.val := by
    funext x y
    rw [angularTest, angularTest]
    split
    next hxy => rw [h _ _ (norm_dirN hxy.1) (norm_dirN hxy.2)]
    rfl
  have hσ : D.finiteSymbol K Ψ = D.finiteSymbol K Φ := by rw [finiteSymbol, finiteSymbol, htest]
  have h' := D.finiteRealizes K Ψ
  rw [hσ] at h'
  exact h'.unique (D.finiteRealizes K Φ)

def AngularN.flipHigh (Ψ : AngularN m) : AngularN m :=
  ⟨fun e n => Ψ.val e (-n), angular_reflect_regular Ψ.regular⟩

namespace AngularNExtraction

/-- A single pair of ordinary subsequences realizes both filtered limits
when the field labels are countable. -/
theorem sequences [Countable ι] [I.NeBot] [G.NeBot] (X : AngularNExtraction D u I G)
    (hI : I ≤ atTop) (hG : G ≤ atTop) :
    ∃ (σ : ℕ → ℕ) (κ : ℕ → ℤ), StrictMono σ ∧ StrictMono κ ∧ (∀ n, 8 ≤ κ n) ∧
    Tendsto κ atTop atTop ∧
    (∀ K a b c x, Tendsto (fun n => X.value (σ n) K a b c x) atTop
      (𝓝 (X.inner K a b c x))) ∧
      ∀ a b c x, Tendsto (fun n => X.inner (κ n) a b c x) atTop (𝓝 (X.outer a b c x)) := by
  have hl : G ≤ map (fun n : ℕ => (n:ℤ) + 8) atTop := by
    intro s hs
    obtain ⟨a,ha⟩ := mem_atTop_sets.mp (mem_map.mp hs)
    refine hG (mem_atTop_sets.mpr ⟨(a:ℤ)+8,fun b hb => ?_⟩)
    have h := ha (b-8).toNat (by omega)
    change (↑(b-8).toNat : ℤ) + 8 ∈ s at h
    rwa [show (↑(b-8).toNat : ℤ) + 8 = b by omega] at h
  obtain ⟨σ,ψ,hσ,hψ,Y,hv,hi,ho⟩ := X.refine (σ := id) (by simpa) hl
  refine ⟨σ,fun n => (ψ n : ℤ) + 8,hσ,fun i j hij => ?_,fun n => ?_,?_,?_,?_⟩
  · exact add_lt_add_left (by exact_mod_cast hψ hij) _
  · change 8 ≤ (ψ n : ℤ) + 8
    omega
  · refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop b.toNat)] with n hn
    omega
  · rw [← hv,← hi]
    exact fun K a b c x => tendsto_map'_iff.mp (Y.first K a b c x)
  · rw [← hi,← ho]
    exact fun a b c x => tendsto_map'_iff.mp (Y.second a b c x)

theorem fourier [NeZero m] {w : ℕ → ι → 𝓢(E,ℂ)}
    (X : AngularNExtraction D (normalized w) I G)
    (i : ℕ) (K : ℤ) (a b c : ι) (Ψ : AngularN m) :
    let J := fun z : E × E => D.finiteSymbol K Ψ z.1 z.2 *
      lamDensity (w i a) z.1 * lamDensity (w i b) z.2 * lamDensity (w i c) (-(z.1+z.2))
    Integrable J ∧ X.value i K a b c Ψ.embed = ∫ z, J z := by
  dsimp only
  rw [X.realizes]
  exact (D.finiteRealizes K Ψ).apply_LambdaL3
    (D.finiteTriSymbol K Ψ).choose_spec (w i a) (w i b) (w i c)

variable [I.NeBot] [G.NeBot] (X : AngularNExtraction D u I G)

theorem outer_congr (A B C : ι) {Ψ Φ : AngularN m}
    (h : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → Ψ.val x y = Φ.val x y) :
    X.outer A B C Ψ.embed = X.outer A B C Φ.embed := by
  have he : ∀ K, X.inner K A B C Ψ.embed = X.inner K A B C Φ.embed := by
    intro K
    have ht := X.finite_first K A B C Ψ
    rw [D.finiteAction_congr K h] at ht
    exact tendsto_nhds_unique ht (X.finite_first K A B C Φ)
  have ht := X.second A B C Ψ.embed
  simp only [he] at ht
  exact tendsto_nhds_unique ht (X.second A B C Φ.embed)

/-- The exchange law holds at the finite regularity threshold. -/
theorem exchange (hG : G ≤ atTop) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i A, ‖u i A‖ ≤ M)
    (A B C : ι) (Ψ : AngularN m) :
    X.outer A B C Ψ.embed = X.outer A C B Ψ.flipHigh.embed := by
  obtain ⟨R,hR,hb⟩ := D.transfer_uniform
  have ht := ((two_zpow_neg_tendsto_zero.mono_left hG).const_mul
    (R * ‖Ψ.jet‖)).mul_const (M ^ 3)
  rw [mul_zero,zero_mul] at ht
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
    ((X.second A B C Ψ.embed).sub (X.second A C B Ψ.flipHigh.embed)).norm ht ?_))
  filter_upwards [(eventually_ge_atTop (8:ℤ)).filter_mono hG] with K hK
  refine le_of_tendsto'
    ((X.finite_first K A B C Ψ).sub (X.finite_first K A C B Ψ.flipHigh)).norm fun i => ?_
  refine (hb Ψ.val _ Ψ.regular (norm_nonneg (AngularN.jet Ψ)) Ψ.bound K hK _ _
    (D.finiteRealizes K Ψ) (D.finiteRealizes K Ψ.flipHigh) (u i A) (u i B) (u i C)).trans ?_
  rw [show R * ‖Ψ.jet‖ * (2:ℝ)^(-K) * M ^ 3 =
    R * ‖Ψ.jet‖ * (2:ℝ)^(-K) * M * M * M by ring]
  gcongr <;> exact hu _ _

end AngularNExtraction

end VacuumTransport
