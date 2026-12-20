module

public import VacuumTransport.TorusWard.Ward

/-!
# The Ward identity for trigonometric polynomials on the torus

Fields on `𝕋^m = (ℝ/2πℤ)^m` are finite Fourier series: finitely supported amplitudes indexed by
frequencies `k : Fin m → ℤ`, with complex symmetric-matrix (or covector) amplitudes and frequency
covector `freq k`. With `S'''`, `S''` the constant-coefficient cubic and quadratic forms of the
first-derivative action (divided by `|𝕋|` and by `i`):

* `cubicModes S₁ U₁ U₂ U₃ = Σ_{k₁+k₂+k₃=0} V̂(k; Û₁(k₁), Û₂(k₂), Û₃(k₃))`;
* `quadModes F W = Σ_k P(k)(F(−k), Ŵ(k))`;
* `lieMetricModes v` and `lieModes v U` are the Fourier coefficients of `𝓛_X b` and `𝓛_X U` for the
  vector field `X = b⁻¹v`;

and `fourier_ward` is the exact torus Ward identity
`S'''_b[𝓛_X b, U₂, U₃] = −S''_b[𝓛_X U₂, U₃] − S''_b[𝓛_X U₃, U₂]` for every finite `X`, `U₂`, `U₃`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix

namespace VacuumTransport

variable {m : ℕ}

/-- The frequency covector of the Fourier mode `k`. -/
def freq (k : Fin m → ℤ) : Fin m → ℂ := fun a => (k a : ℂ)

lemma freq_add (k l : Fin m → ℤ) : freq (k + l) = freq k + freq l := by
  funext a; simp [freq]

lemma freq_neg (k : Fin m → ℤ) : freq (-k) = -freq k := by
  funext a; simp [freq]

lemma freq_sub (k l : Fin m → ℤ) : freq (k - l) = freq k - freq l := by
  funext a; simp [freq]

lemma freq_triangle (k₁ k₂ : Fin m → ℤ) : freq k₁ + freq k₂ + freq (-k₁ - k₂) = 0 := by
  rw [freq_sub, freq_neg]; abel

/-- Complex symmetric-matrix amplitudes of a trigonometric polynomial. -/
abbrev MatModes (m : ℕ) := (Fin m → ℤ) →₀ Matrix (Fin m) (Fin m) ℂ
/-- Complex covector amplitudes of a trigonometric polynomial. -/
abbrev CovModes (m : ℕ) := (Fin m → ℤ) →₀ (Fin m → ℂ)

variable (G : Matrix (Fin m) (Fin m) ℂ) (j : ℂ)

/-- The cubic form `Σ_{k₁+k₂+k₃=0} V̂(k; Û₁(k₁), Û₂(k₂), Û₃(k₃))`, with `Û₁` supported in `S₁`. -/
def cubicModes (S₁ : Finset (Fin m → ℤ)) (U₁ : (Fin m → ℤ) → Matrix (Fin m) (Fin m) ℂ)
    (U₂ U₃ : MatModes m) : ℂ :=
  ∑ k₁ ∈ S₁, ∑ k₂ ∈ U₂.support,
    VhatI G j (freq k₁) (U₁ k₁) (freq k₂) (U₂ k₂) (freq (-k₁ - k₂)) (U₃ (-k₁ - k₂))

/-- The quadratic form `Σ_k P(k)(F(−k), Ŵ(k))`. -/
def quadModes (F : (Fin m → ℤ) → Matrix (Fin m) (Fin m) ℂ) (W : MatModes m) : ℂ :=
  ∑ k ∈ W.support, PformI G j (freq k) (F (-k)) (W k)

/-- Fourier coefficients of `𝓛_X b` for `X = b⁻¹v` (up to the factor `i`). -/
def lieMetricModes (v : CovModes m) : (Fin m → ℤ) → Matrix (Fin m) (Fin m) ℂ :=
  fun k => symI (freq k) (v k)

/-- Fourier coefficients of `𝓛_X U` for `X = b⁻¹v` (up to the factor `i`): the convolution of
the Lie-derivative symbol `ℓ`. -/
def lieModes (v : CovModes m) (U : MatModes m) : (Fin m → ℤ) → Matrix (Fin m) (Fin m) ℂ :=
  fun q => ∑ k₁ ∈ v.support, ellI G (freq k₁) (v k₁) (freq (q - k₁)) (U (q - k₁))

section aux

variable {G}

lemma PcoreI_zero_left (ξ : Fin m → ℂ) (W : Matrix (Fin m) (Fin m) ℂ) : PcoreI G ξ 0 W = 0 := by
  simp [PcoreI]

lemma PcoreI_zero_right (ξ : Fin m → ℂ) (U : Matrix (Fin m) (Fin m) ℂ) : PcoreI G ξ U 0 = 0 := by
  simp [PcoreI]

lemma PformI_sum_left {ι : Type*} (s : Finset ι) (ξ : Fin m → ℂ)
    (f : ι → Matrix (Fin m) (Fin m) ℂ) (W : Matrix (Fin m) (Fin m) ℂ) :
    PformI G j ξ (∑ i ∈ s, f i) W = ∑ i ∈ s, PformI G j ξ (f i) W := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PformI, PcoreI_zero_left]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, ← ih, PformI, PformI, PformI,
      PcoreI_add_left, mul_add]

lemma ellI_zero (ξ₁ v ξ₂ : Fin m → ℂ) : ellI G ξ₁ v ξ₂ 0 = 0 := by
  simp [ellI]

/-- Reindexing a sum over the second frequency to the third along `k₁ + k₂ + k₃ = 0`, when the
summand vanishes outside both supports. -/
lemma sum_reindex_triangle {M : Type*} [AddCommMonoid M] (k₁ : Fin m → ℤ)
    (B C : Finset (Fin m → ℤ)) (g : (Fin m → ℤ) → M)
    (hB : ∀ k, k ∉ B → g k = 0) (hC : ∀ k, -k₁ - k ∉ C → g k = 0) :
    ∑ k ∈ B, g k = ∑ k ∈ C, g (-k₁ - k) := by
  classical
  set φ : (Fin m → ℤ) → (Fin m → ℤ) := fun k => -k₁ - k with hφ
  have hφφ : ∀ k, φ (φ k) = k := fun k => by simp only [hφ]; abel
  have hinj : Function.Injective φ := fun a b h => by rw [← hφφ a, h, hφφ]
  have h1 : ∑ k ∈ B, g k = ∑ k ∈ B ∪ C.image φ, g k :=
    sum_subset subset_union_left fun k _ hkB => hB k hkB
  have h2 : B ∪ C.image φ = (B.image φ ∪ C).image φ := by
    ext k
    simp only [mem_union, mem_image]
    constructor
    · rintro (hk | ⟨c, hc, rfl⟩)
      · exact ⟨φ k, Or.inl ⟨k, hk, rfl⟩, hφφ k⟩
      · exact ⟨c, Or.inr hc, rfl⟩
    · rintro ⟨c, (⟨b, hb, rfl⟩ | hc), rfl⟩
      · exact Or.inl (by rwa [hφφ])
      · exact Or.inr ⟨c, hc, rfl⟩
  have h3 : ∑ k ∈ C, g (φ k) = ∑ k ∈ B.image φ ∪ C, g (φ k) :=
    sum_subset subset_union_right fun k _ hkC => hC (φ k) (by rw [show -k₁ - φ k = k from hφφ k]; exact hkC)
  rw [h1, h2, sum_image fun a _ b _ h => hinj h, h3]

end aux

/-- **The torus Ward identity for trigonometric polynomials**:
`S'''_b[𝓛_X b, U₂, U₃] = −S''_b[𝓛_X U₂, U₃] − S''_b[𝓛_X U₃, U₂]` for every finite vector field
`X = b⁻¹v` and symmetric amplitude fields `U₂`, `U₃`. -/
theorem fourier_ward (hG : SymM G) (v : CovModes m) (U₂ U₃ : MatModes m)
    (hU₂ : ∀ k, SymM (U₂ k)) (hU₃ : ∀ k, SymM (U₃ k)) :
    cubicModes G j v.support (lieMetricModes v) U₂ U₃
      = -quadModes G j (lieModes G v U₂) U₃ - quadModes G j (lieModes G v U₃) U₂ := by
  -- pointwise Ward identity on each triangle
  have hpt : cubicModes G j v.support (lieMetricModes v) U₂ U₃
      = ∑ k₁ ∈ v.support, ∑ k₂ ∈ U₂.support,
          (-PformI G j (freq (-k₁ - k₂)) (ellI G (freq k₁) (v k₁) (freq k₂) (U₂ k₂)) (U₃ (-k₁ - k₂))
            - PformI G j (freq k₂) (ellI G (freq k₁) (v k₁) (freq (-k₁ - k₂)) (U₃ (-k₁ - k₂)))
              (U₂ k₂)) := by
    refine sum_congr rfl fun k₁ _ => sum_congr rfl fun k₂ _ => ?_
    exact torus_ward hG j (freq_triangle k₁ k₂) (v k₁) (hU₂ k₂) (hU₃ _)
  -- the first quadratic term, reindexed from `k₃` to `k₂`
  have hq₁ : quadModes G j (lieModes G v U₂) U₃
      = ∑ k₁ ∈ v.support, ∑ k₂ ∈ U₂.support,
          PformI G j (freq (-k₁ - k₂)) (ellI G (freq k₁) (v k₁) (freq k₂) (U₂ k₂))
            (U₃ (-k₁ - k₂)) := by
    simp only [quadModes, lieModes, PformI_sum_left]
    rw [sum_comm]
    refine sum_congr rfl fun k₁ _ => ?_
    rw [sum_reindex_triangle k₁ U₂.support U₃.support]
    · refine sum_congr rfl fun k₃ _ => ?_
      rw [show -k₁ - (-k₁ - k₃) = k₃ by abel, show -k₁ - k₃ = -k₃ - k₁ by abel]
    · intro k hk
      rw [Finsupp.notMem_support_iff.mp hk, ellI_zero, PformI, PcoreI_zero_left, mul_zero]
    · intro k hk
      rw [Finsupp.notMem_support_iff.mp hk, PformI, PcoreI_zero_right, mul_zero]
  -- the second quadratic term needs no reindexing
  have hq₂ : quadModes G j (lieModes G v U₃) U₂
      = ∑ k₁ ∈ v.support, ∑ k₂ ∈ U₂.support,
          PformI G j (freq k₂) (ellI G (freq k₁) (v k₁) (freq (-k₁ - k₂)) (U₃ (-k₁ - k₂)))
            (U₂ k₂) := by
    simp only [quadModes, lieModes, PformI_sum_left]
    rw [sum_comm]
    refine sum_congr rfl fun k₁ _ => sum_congr rfl fun k₂ _ => ?_
    rw [show -k₂ - k₁ = -k₁ - k₂ by abel]
  rw [hpt, hq₁, hq₂, ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k₁ _ => ?_
  rw [← sum_neg_distrib, ← sum_sub_distrib]

end VacuumTransport

end
