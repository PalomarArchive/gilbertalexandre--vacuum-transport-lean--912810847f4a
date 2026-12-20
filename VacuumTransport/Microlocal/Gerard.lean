module

public import VacuumTransport.Microlocal.DefectMeasure

/-!
# The defect measure via Riesz–Markov–Kakutani

Steps 5–6 of `VacuumTransport.Microlocal.DefectMeasure`: for a `TentConvergent` sequence the limit
form `Lf` is represented by a finite positive Radon measure on `ℝ^m × 𝕊^{m−1}`
(`TentConvergent.exists_measure`). Combined with the diagonal extraction this is Gérard's theorem
for scalar sequences (`exists_defectMeasure`, `tendsto_op_defectMeasure`) and, by polarization,
for `ℂ^N`-valued sequences (`exists_matrixDefectMeasure`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Metric ComplexConjugate
open scoped ENNReal CompactlySupported

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-! ### The real limit form -/

/-- The limit form on real symbols, `Re Lf v g s`. -/
def LR (v : ℕ → L2 m) (g s : Rm m → ℝ) : ℝ := (Lf v (fun x => (g x : ℂ)) (fun ω => (s ω : ℂ))).re

lemma continuous_ofReal_comp {g : Rm m → ℝ} (hg : Continuous g) : Continuous fun x => (g x : ℂ) :=
  Complex.continuous_ofReal.comp hg

lemma hasCompactSupport_ofReal_comp {g : Rm m → ℝ} (hgs : HasCompactSupport g) :
    HasCompactSupport fun x => (g x : ℂ) :=
  hgs.comp_left Complex.ofReal_zero

namespace TentConvergent

variable {v : ℕ → L2 m} (hv : TentConvergent v)

include hv

lemma Lf_ofReal {g : Rm m → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) {s : Rm m → ℝ}
    (hs : Continuous s) : Lf v (fun x => (g x : ℂ)) (fun ω => (s ω : ℂ)) = (LR v g s : ℂ) := by
  apply Complex.ext
  · simp [LR]
  · simp [hv.im_Lf_eq_zero hg hgs hs]

lemma tendsto_LR {g : Rm m → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) {s : Rm m → ℝ}
    (hs : Continuous s) : Tendsto (fun k => qf (v k) (fun x => (g x : ℂ)) (fun ω => (s ω : ℂ)))
      atTop (𝓝 (LR v g s : ℂ)) := by
  rw [← hv.Lf_ofReal hg hgs hs]
  exact hv.tendsto_Lf (continuous_ofReal_comp hg) (hasCompactSupport_ofReal_comp hgs)
    (continuous_ofReal_comp hs)

lemma LR_congr_sphere (g : Rm m → ℝ) {s t : Rm m → ℝ} (h : ∀ ω : Rm m, ‖ω‖ = 1 → s ω = t ω) :
    LR v g s = LR v g t := by
  simp only [LR]
  rw [hv.Lf_congr_sphere _ fun ω hω => by rw [h ω hω]]

lemma LR_add_left {g₁ g₂ : Rm m → ℝ} (h₁ : Continuous g₁) (h₁s : HasCompactSupport g₁)
    (h₂ : Continuous g₂) (h₂s : HasCompactSupport g₂) {s : Rm m → ℝ} (hs : Continuous s) :
    LR v (fun x => g₁ x + g₂ x) s = LR v g₁ s + LR v g₂ s := by
  simp only [LR, Complex.ofReal_add]
  rw [hv.Lf_add_left (continuous_ofReal_comp h₁) (hasCompactSupport_ofReal_comp h₁s)
    (continuous_ofReal_comp h₂) (hasCompactSupport_ofReal_comp h₂s) (continuous_ofReal_comp hs),
    Complex.add_re]

lemma LR_sub_left {g₁ g₂ : Rm m → ℝ} (h₁ : Continuous g₁) (h₁s : HasCompactSupport g₁)
    (h₂ : Continuous g₂) (h₂s : HasCompactSupport g₂) {s : Rm m → ℝ} (hs : Continuous s) :
    LR v (fun x => g₁ x - g₂ x) s = LR v g₁ s - LR v g₂ s := by
  simp only [LR, Complex.ofReal_sub]
  rw [hv.Lf_sub_left (continuous_ofReal_comp h₁) (hasCompactSupport_ofReal_comp h₁s)
    (continuous_ofReal_comp h₂) (hasCompactSupport_ofReal_comp h₂s) (continuous_ofReal_comp hs),
    Complex.sub_re]

lemma LR_smul_left {g : Rm m → ℝ} (h : Continuous g) (hs' : HasCompactSupport g) (c : ℝ)
    {s : Rm m → ℝ} (hs : Continuous s) : LR v (fun x => c * g x) s = c * LR v g s := by
  simp only [LR, Complex.ofReal_mul]
  rw [hv.Lf_smul_left (continuous_ofReal_comp h) (hasCompactSupport_ofReal_comp hs') (c : ℂ)
    (continuous_ofReal_comp hs), Complex.re_ofReal_mul]

lemma LR_add_right {g : Rm m → ℝ} (h : Continuous g) (hs' : HasCompactSupport g)
    {s₁ s₂ : Rm m → ℝ} (h₁ : Continuous s₁) (h₂ : Continuous s₂) :
    LR v g (fun ω => s₁ ω + s₂ ω) = LR v g s₁ + LR v g s₂ := by
  simp only [LR, Complex.ofReal_add]
  rw [hv.Lf_add_right (continuous_ofReal_comp h) (hasCompactSupport_ofReal_comp hs')
    (continuous_ofReal_comp h₁) (continuous_ofReal_comp h₂), Complex.add_re]

lemma LR_sub_right {g : Rm m → ℝ} (h : Continuous g) (hs' : HasCompactSupport g)
    {s₁ s₂ : Rm m → ℝ} (h₁ : Continuous s₁) (h₂ : Continuous s₂) :
    LR v g (fun ω => s₁ ω - s₂ ω) = LR v g s₁ - LR v g s₂ := by
  simp only [LR, Complex.ofReal_sub]
  rw [hv.Lf_sub_right (continuous_ofReal_comp h) (hasCompactSupport_ofReal_comp hs')
    (continuous_ofReal_comp h₁) (continuous_ofReal_comp h₂), Complex.sub_re]

lemma LR_smul_right {g : Rm m → ℝ} (h : Continuous g) (hs' : HasCompactSupport g)
    {s : Rm m → ℝ} (hs : Continuous s) (c : ℝ) : LR v g (fun ω => c * s ω) = c * LR v g s := by
  simp only [LR, Complex.ofReal_mul]
  rw [hv.Lf_smul_right (continuous_ofReal_comp h) (hasCompactSupport_ofReal_comp hs')
    (continuous_ofReal_comp hs) (c : ℂ), Complex.re_ofReal_mul]

lemma LR_sum_right {g : Rm m → ℝ} (h : Continuous g) (hs' : HasCompactSupport g) {ι : Type*}
    (S : Finset ι) {s : ι → Rm m → ℝ} (hs : ∀ i ∈ S, Continuous (s i)) :
    LR v g (fun ω => ∑ i ∈ S, s i ω) = ∑ i ∈ S, LR v g (s i) := by
  simp only [LR, Complex.ofReal_sum]
  rw [hv.Lf_sum_right (continuous_ofReal_comp h) (hasCompactSupport_ofReal_comp hs') S
    (σ := fun i ω => (s i ω : ℂ)) fun i hi => continuous_ofReal_comp (hs i hi), Complex.re_sum]

lemma LR_zero_right (g : Rm m → ℝ) : LR v g (fun _ => 0) = 0 := by
  simp only [LR, Complex.ofReal_zero]
  rw [hv.Lf_zero_right, Complex.zero_re]

lemma LR_nonneg {g : Rm m → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g)
    (hg0 : ∀ x, 0 ≤ g x) {s : Rm m → ℝ} (hs : Continuous s)
    (hs0 : ∀ ω : Rm m, ‖ω‖ = 1 → 0 ≤ s ω) : 0 ≤ LR v g s :=
  (hv.Lf_nonneg hg hgs hg0 hs hs0).1

/-- **Domination**: `|LR d s| ≤ LR θ s` when `|d| ≤ θ` and `s ≥ 0` on the sphere. -/
lemma abs_LR_le {d θ : Rm m → ℝ} (hd : Continuous d) (hds : HasCompactSupport d)
    (hθ : Continuous θ) (hθs : HasCompactSupport θ) (hdθ : ∀ x, |d x| ≤ θ x) {s : Rm m → ℝ}
    (hs : Continuous s) (hs0 : ∀ ω : Rm m, ‖ω‖ = 1 → 0 ≤ s ω) : |LR v d s| ≤ LR v θ s := by
  have h1 := hv.LR_nonneg (g := fun x => θ x - d x) (hθ.sub hd) (hθs.sub hds)
    (fun x => by linarith [(abs_le.mp (hdθ x)).2]) hs hs0
  have h2 := hv.LR_nonneg (g := fun x => θ x + d x) (hθ.add hd) (hθs.add hds)
    (fun x => by linarith [(abs_le.mp (hdθ x)).1]) hs hs0
  rw [hv.LR_sub_left hθ hθs hd hds hs] at h1
  rw [hv.LR_add_left hθ hθs hd hds hs] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `|LR g s| ≤ C² B S` for `|g| ≤ B` and `|s| ≤ S` on the sphere. -/
lemma abs_LR_le_bound {C : ℝ} (hC : ∀ k, ‖v k‖ ≤ C) {g : Rm m → ℝ} (hg : Continuous g)
    (hgs : HasCompactSupport g) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |g x| ≤ B) {s : Rm m → ℝ}
    (hs : Continuous s) {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ ω : Rm m, ‖ω‖ = 1 → |s ω| ≤ S) :
    |LR v g s| ≤ C ^ 2 * (B * S) := by
  refine (Complex.abs_re_le_norm _).trans ((hv.norm_Lf_le hC (continuous_ofReal_comp hg)
    (hasCompactSupport_ofReal_comp hgs) hB0 (fun x => by simpa using hB x)
    (continuous_ofReal_comp hs)).trans ?_)
  have : supS (fun ω => (s ω : ℂ)) ≤ S :=
    supS_le hS0 fun ω hω => by simpa using hS ω hω
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hB0) (sq_nonneg C)

end TentConvergent

/-! ### Tents on the sphere -/

/-- The sphere `𝕊^{m−1}` and the phase space `ℝ^m × 𝕊^{m−1}`. -/
abbrev Sph (m : ℕ) := sphere (0 : Rm m) 1

/-- Phase space `ℝ^m × 𝕊^{m−1}`. -/
abbrev Xs (m : ℕ) := Rm m × Sph m

/-- Real tents at scale `δn n`. -/
def tn (n : ℕ) (j : Fin m → ℤ) : Rm m → ℝ := tent (δn n) j

/-- Normalized grid points. -/
def pS (n : ℕ) (j : Fin m → ℤ) : Rm m := ‖gridPt (δn n) j‖⁻¹ • gridPt (δn n) j

lemma continuous_tn (n : ℕ) (j : Fin m → ℤ) : Continuous (tn n j) := continuous_tent _ _

lemma tn_nonneg (n : ℕ) (j : Fin m → ℤ) (ω : Rm m) : 0 ≤ tn n j ω := tent_nonneg _ _ _

lemma tn_le_one (n : ℕ) (j : Fin m → ℤ) (ω : Rm m) : tn n j ω ≤ 1 := tent_le_one _ _ _

/-- The tents of `box (n + 3)` form a partition of unity on the sphere. -/
lemma sum_tn_sphere (n : ℕ) {ω : Rm m} (hω : ‖ω‖ = 1) : ∑ j ∈ box (n + 3), tn n j ω = 1 := by
  refine sum_tent_eq_one (δn_pos n) fun j => (abs_coord_le_norm ω j).trans ?_
  have : δn n * (((n + 3 : ℕ) : ℝ) - 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
    unfold δn; push_cast; field_simp; ring
  rw [this, hω, le_div_iff₀ (by positivity)]
  linarith

lemma eventually_sqrt_mul_δn_lt {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Real.sqrt m * δn n < η := by
  have h := tendsto_δn.const_mul (Real.sqrt m)
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hη)).exists_forall_of_atTop

/-- A tent that does not vanish at a unit vector `ω` sits at a grid point whose normalization is a
unit vector within `2 √m δ` of `ω`. -/
lemma pS_near {n : ℕ} (hn : Real.sqrt m * δn n < 1) {ω : Rm m} (hω : ‖ω‖ = 1)
    {j : Fin m → ℤ} (h : tn n j ω ≠ 0) :
    pS n j ∈ Sph m ∧ dist (pS n j) ω ≤ 2 * (Real.sqrt m * δn n) := by
  have h1 := norm_sub_gridPt_le (δn_pos n) h
  have hp : gridPt (δn n) j ≠ 0 := by
    intro h0
    rw [h0, sub_zero, hω] at h1
    linarith
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  refine ⟨normalize_mem_sphere hp, ?_⟩
  rw [dist_eq_norm]
  have h2 := norm_normalize_sub_le (y := gridPt (δn n) j) hω0
  rw [hω, inv_one, one_smul, div_one, norm_sub_rev (gridPt (δn n) j)] at h2
  exact h2.trans (by linarith)

/-! ### Slices of compactly supported functions on phase space -/

open Classical in
/-- The slice `x ↦ f(x, y)` at a point `y` of the sphere (and `0` off the sphere). -/
def sl (f : C_c(Xs m, ℝ)) (y : Rm m) (x : Rm m) : ℝ :=
  if h : y ∈ Sph m then f (x, ⟨y, h⟩) else 0

/-- The spatial projection of the support. -/
def K₁ (f : C_c(Xs m, ℝ)) : Set (Rm m) := Prod.fst '' tsupport f

lemma isCompact_K₁ (f : C_c(Xs m, ℝ)) : IsCompact (K₁ f) :=
  f.hasCompactSupport.isCompact.image continuous_fst

lemma sl_of_mem (f : C_c(Xs m, ℝ)) {y : Rm m} (hy : y ∈ Sph m) (x : Rm m) :
    sl f y x = f (x, ⟨y, hy⟩) := by
  unfold sl; exact dite_eq_left hy

lemma sl_of_not_mem (f : C_c(Xs m, ℝ)) {y : Rm m} (hy : y ∉ Sph m) (x : Rm m) : sl f y x = 0 := by
  unfold sl; exact dite_eq_right hy

lemma sl_eq_zero (f : C_c(Xs m, ℝ)) (y : Rm m) {x : Rm m} (hx : x ∉ K₁ f) : sl f y x = 0 := by
  by_cases hy : y ∈ Sph m
  · rw [sl_of_mem f hy]
    by_contra h
    exact hx ⟨(x, ⟨y, hy⟩), subset_tsupport _ h, rfl⟩
  · exact sl_of_not_mem f hy x

lemma continuous_sl (f : C_c(Xs m, ℝ)) (y : Rm m) : Continuous (sl f y) := by
  by_cases hy : y ∈ Sph m
  · rw [show sl f y = fun x => f (x, ⟨y, hy⟩) from funext (sl_of_mem f hy)]
    exact f.continuous.comp (continuous_id.prodMk continuous_const)
  · rw [show sl f y = fun _ => 0 from funext (sl_of_not_mem f hy)]
    exact continuous_const

lemma hasCompactSupport_sl (f : C_c(Xs m, ℝ)) (y : Rm m) : HasCompactSupport (sl f y) :=
  HasCompactSupport.intro (isCompact_K₁ f) fun _ hx => sl_eq_zero f y hx

lemma sl_add (f g : C_c(Xs m, ℝ)) (y x : Rm m) : sl (f + g) y x = sl f y x + sl g y x := by
  by_cases hy : y ∈ Sph m
  · simp [sl_of_mem _ hy]
  · simp [sl_of_not_mem _ hy]

lemma sl_smul (c : ℝ) (f : C_c(Xs m, ℝ)) (y x : Rm m) : sl (c • f) y x = c * sl f y x := by
  by_cases hy : y ∈ Sph m
  · simp [sl_of_mem _ hy]
  · simp [sl_of_not_mem _ hy]

lemma sl_nonneg {f : C_c(Xs m, ℝ)} (hf : 0 ≤ f) (y x : Rm m) : 0 ≤ sl f y x := by
  by_cases hy : y ∈ Sph m
  · rw [sl_of_mem _ hy]; exact hf _
  · rw [sl_of_not_mem _ hy]

/-- A cutoff `0 ≤ θ ≤ 1` with compact support, equal to `1` on a compact set. -/
lemma exists_cutoff {K : Set (Rm m)} (hK : IsCompact K) :
    ∃ θ : Rm m → ℝ, Continuous θ ∧ HasCompactSupport θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      ∀ x ∈ K, θ x = 1 := by
  obtain ⟨θ, h1, -, h3, h4⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (Set.disjoint_empty K)
  exact ⟨θ, θ.continuous, h3, fun x => h4 x, fun x hx => h1 hx⟩

lemma exists_bound_Cc (f : C_c(Xs m, ℝ)) : ∃ B, 0 ≤ B ∧ ∀ z, |f z| ≤ B := by
  obtain ⟨B, hB⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  exact ⟨max B 0, le_max_right _ _, fun z => (hB z).trans (le_max_left _ _)⟩

/-- `|sl f y| ≤ B θ` for a cutoff `θ = 1` on the spatial support. -/
lemma abs_sl_le (f : C_c(Xs m, ℝ)) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z, |f z| ≤ B) {θ : Rm m → ℝ}
    (hθ0 : ∀ x, 0 ≤ θ x) (hθ1 : ∀ x ∈ K₁ f, θ x = 1) (y x : Rm m) : |sl f y x| ≤ B * θ x := by
  by_cases hx : x ∈ K₁ f
  · rw [hθ1 x hx, mul_one]
    by_cases hy : y ∈ Sph m
    · rw [sl_of_mem _ hy]; exact hB _
    · rw [sl_of_not_mem _ hy, abs_zero]; exact hB0
  · rw [sl_eq_zero f y hx, abs_zero]
    exact mul_nonneg hB0 (hθ0 x)

/-! ### The approximating functionals -/

/-- `A v n f = Σⱼ LR v (f(·, ωⱼ)) tentⱼ` over the tents of scale `δn n`. -/
def A (v : ℕ → L2 m) (n : ℕ) (f : C_c(Xs m, ℝ)) : ℝ :=
  ∑ j ∈ box (n + 3), LR v (sl f (pS n j)) (tn n j)

namespace TentConvergent

variable {v : ℕ → L2 m} (hv : TentConvergent v)

include hv

lemma A_add (n : ℕ) (f g : C_c(Xs m, ℝ)) : A v n (f + g) = A v n f + A v n g := by
  simp only [A, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show sl (f + g) (pS n j) = fun x => sl f (pS n j) x + sl g (pS n j) x from
    funext (sl_add f g _), hv.LR_add_left (continuous_sl _ _) (hasCompactSupport_sl _ _)
    (continuous_sl _ _) (hasCompactSupport_sl _ _) (continuous_tn n j)]

lemma A_smul (n : ℕ) (c : ℝ) (f : C_c(Xs m, ℝ)) : A v n (c • f) = c * A v n f := by
  simp only [A, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show sl (c • f) (pS n j) = fun x => c * sl f (pS n j) x from funext (sl_smul c f _),
    hv.LR_smul_left (continuous_sl _ _) (hasCompactSupport_sl _ _) c (continuous_tn n j)]

lemma A_nonneg (n : ℕ) {f : C_c(Xs m, ℝ)} (hf : 0 ≤ f) : 0 ≤ A v n f :=
  Finset.sum_nonneg fun j _ => hv.LR_nonneg (continuous_sl _ _) (hasCompactSupport_sl _ _)
    (sl_nonneg hf _) (continuous_tn n j) fun ω _ => tn_nonneg n j ω

/-- **Domination of tent sums**: `|Σᵢ LR dᵢ sᵢ| ≤ LR θ (Σᵢ sᵢ)` when each `dᵢ` is dominated by `θ`
unless `sᵢ` vanishes on the sphere. -/
lemma abs_sum_LR_le {ι : Type*} (S : Finset ι) {d : ι → Rm m → ℝ}
    (hd : ∀ i, Continuous (d i)) (hds : ∀ i, HasCompactSupport (d i)) {θ : Rm m → ℝ}
    (hθ : Continuous θ) (hθs : HasCompactSupport θ) (hθ0 : ∀ x, 0 ≤ θ x)
    {s : ι → Rm m → ℝ} (hs : ∀ i, Continuous (s i)) (hs0 : ∀ i ω, 0 ≤ s i ω)
    (hdθ : ∀ i ∈ S, (∀ ω : Rm m, ‖ω‖ = 1 → s i ω = 0) ∨ ∀ x, |d i x| ≤ θ x) :
    |∑ i ∈ S, LR v (d i) (s i)| ≤ LR v θ (fun ω => ∑ i ∈ S, s i ω) := by
  rw [hv.LR_sum_right hθ hθs S fun i _ => hs i]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rcases hdθ i hi with h | h
  · rw [hv.LR_congr_sphere (d i) h, hv.LR_zero_right, abs_zero]
    exact hv.LR_nonneg hθ hθs hθ0 (hs i) fun ω _ => hs0 i ω
  · exact hv.abs_LR_le (hd i) (hds i) hθ hθs h (hs i) fun ω _ => hs0 i ω

/-- `LR θ s ≤ C² sup θ` for a partition of unity `s` on the sphere. -/
lemma LR_cutoff_le {C : ℝ} (hC : ∀ k, ‖v k‖ ≤ C) {θ : Rm m → ℝ} (hθ : Continuous θ)
    (hθs : HasCompactSupport θ) {B : ℝ} (hB0 : 0 ≤ B) (hθB : ∀ x, |θ x| ≤ B) {s : Rm m → ℝ}
    (hs : Continuous s) (hs1 : ∀ ω : Rm m, ‖ω‖ = 1 → s ω = 1) : LR v θ s ≤ C ^ 2 * B := by
  have := hv.abs_LR_le_bound hC hθ hθs hB0 hθB hs zero_le_one
    fun ω hω => by rw [hs1 ω hω, abs_one]
  rw [mul_one] at this
  exact (le_abs_self _).trans this

/-- `|A v n f| ≤ C² sup |f|`. -/
lemma abs_A_le {C : ℝ} (hC : ∀ k, ‖v k‖ ≤ C) (n : ℕ) (f : C_c(Xs m, ℝ)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z, |f z| ≤ B) : |A v n f| ≤ C ^ 2 * B := by
  obtain ⟨θ, hθ, hθs, hθ01, hθ1⟩ := exists_cutoff (isCompact_K₁ f)
  have hBθ : Continuous fun x => B * θ x := continuous_const.mul hθ
  refine (hv.abs_sum_LR_le _ (fun j => continuous_sl _ _) (fun j => hasCompactSupport_sl _ _)
    hBθ hθs.mul_left (fun x => mul_nonneg hB0 (hθ01 x).1) (continuous_tn n)
    (tn_nonneg n) fun j _ => Or.inr (abs_sl_le f hB0 hB (fun x => (hθ01 x).1) hθ1 _)).trans ?_
  refine hv.LR_cutoff_le hC hBθ hθs.mul_left hB0 (fun x => ?_)
    (continuous_finsetSum _ fun j _ => continuous_tn n j) fun ω hω => sum_tn_sphere n hω
  rw [abs_of_nonneg (mul_nonneg hB0 (hθ01 x).1)]
  exact mul_le_of_le_one_right hB0 (hθ01 x).2

/-- **Cauchy estimate**: `|A v n f − A v n' f| ≤ C² ε` at fine scales. The tents of both scales
are refined to the products `tentⱼ tent'ₗ`; on a product that does not vanish on the sphere the
slices at `ωⱼ` and `ω'ₗ` differ by at most `ε θ`, so positivity bounds the difference by
`ε LR θ 1`. -/
lemma A_cauchy {C : ℝ} (hC : ∀ k, ‖v k‖ ≤ C) (f : C_c(Xs m, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ n' ≥ n₀, |A v n f - A v n' f| ≤ C ^ 2 * ε := by
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuous_iff.mp
    (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous) ε hε
  obtain ⟨n₀, hn₀⟩ := eventually_sqrt_mul_δn_lt (m := m) (lt_min (by positivity : 0 < η / 4)
    one_pos)
  obtain ⟨θ, hθ, hθs, hθ01, hθ1⟩ := exists_cutoff (isCompact_K₁ f)
  refine ⟨n₀, fun n hn n' hn' => ?_⟩
  have h1 := hn₀ n hn
  have h2 := hn₀ n' hn'
  have hmin1 := min_le_left (η / 4) 1
  have hmin2 := min_le_right (η / 4) 1
  set S : Finset ((Fin m → ℤ) × (Fin m → ℤ)) := box (n + 3) ×ˢ box (n' + 3) with hS
  set τ : (Fin m → ℤ) × (Fin m → ℤ) → Rm m → ℝ := fun p ω => tn n p.1 ω * tn n' p.2 ω with hτ
  have hτc : ∀ p, Continuous (τ p) := fun p => (continuous_tn n p.1).mul (continuous_tn n' p.2)
  have hτ0 : ∀ p ω, 0 ≤ τ p ω := fun p ω => mul_nonneg (tn_nonneg _ _ _) (tn_nonneg _ _ _)
  have eA : A v n f = ∑ p ∈ S, LR v (sl f (pS n p.1)) (τ p) := by
    rw [hS, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    show LR v (sl f (pS n j)) (tn n j) = ∑ l ∈ box (n' + 3), LR v (sl f (pS n j)) (τ (j, l))
    rw [← hv.LR_sum_right (continuous_sl _ _) (hasCompactSupport_sl _ _) _
      (s := fun l => τ (j, l)) fun l _ => hτc (j, l)]
    refine hv.LR_congr_sphere _ fun ω hω => ?_
    simp only [hτ]
    rw [← Finset.mul_sum, sum_tn_sphere n' hω, mul_one]
  have eA' : A v n' f = ∑ p ∈ S, LR v (sl f (pS n' p.2)) (τ p) := by
    rw [hS, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    show LR v (sl f (pS n' l)) (tn n' l) = ∑ j ∈ box (n + 3), LR v (sl f (pS n' l)) (τ (j, l))
    rw [← hv.LR_sum_right (continuous_sl _ _) (hasCompactSupport_sl _ _) _
      (s := fun j => τ (j, l)) fun j _ => hτc (j, l)]
    refine hv.LR_congr_sphere _ fun ω hω => ?_
    simp only [hτ]
    rw [← Finset.sum_mul, sum_tn_sphere n hω, one_mul]
  have eD : A v n f - A v n' f =
      ∑ p ∈ S, LR v (fun x => sl f (pS n p.1) x - sl f (pS n' p.2) x) (τ p) := by
    rw [eA, eA', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hv.LR_sub_left (continuous_sl _ _) (hasCompactSupport_sl _ _) (continuous_sl _ _)
      (hasCompactSupport_sl _ _) (hτc p)]
  have hεθ : Continuous fun x => ε * θ x := continuous_const.mul hθ
  rw [eD]
  refine (hv.abs_sum_LR_le S (d := fun p x => sl f (pS n p.1) x - sl f (pS n' p.2) x)
    (fun p => (continuous_sl _ _).sub (continuous_sl _ _))
    (fun p => (hasCompactSupport_sl _ _).sub (hasCompactSupport_sl _ _)) hεθ hθs.mul_left
    (fun x => mul_nonneg hε.le (hθ01 x).1) hτc hτ0 fun p _ => ?_).trans ?_
  · by_cases hp : ∀ ω : Rm m, ‖ω‖ = 1 → τ p ω = 0
    · exact Or.inl hp
    right
    push Not at hp
    obtain ⟨ω, hω, hne⟩ := hp
    obtain ⟨hy, hdy⟩ := pS_near (h1.trans_le hmin2) hω (left_ne_zero_of_mul hne)
    obtain ⟨hy', hdy'⟩ := pS_near (h2.trans_le hmin2) hω (right_ne_zero_of_mul hne)
    have hd : dist (pS n p.1) (pS n' p.2) < η := by
      have := dist_triangle_right (pS n p.1) (pS n' p.2) ω
      linarith
    intro x
    by_cases hx : x ∈ K₁ f
    · rw [hθ1 x hx, mul_one, sl_of_mem f hy, sl_of_mem f hy']
      have hdx : dist ((x, ⟨pS n p.1, hy⟩) : Xs m) (x, ⟨pS n' p.2, hy'⟩) < η := by
        simp only [Prod.dist_eq, dist_self, Subtype.dist_eq]
        exact max_lt hη hd
      have := hηε hdx
      rw [Real.dist_eq] at this
      exact this.le
    · rw [sl_eq_zero f _ hx, sl_eq_zero f _ hx, sub_zero, abs_zero]
      exact mul_nonneg hε.le (hθ01 x).1
  · refine hv.LR_cutoff_le hC hεθ hθs.mul_left hε.le (fun x => ?_)
      (continuous_finsetSum _ fun p _ => hτc p) fun ω hω => ?_
    · rw [abs_of_nonneg (mul_nonneg hε.le (hθ01 x).1)]
      exact mul_le_of_le_one_right hε.le (hθ01 x).2
    · rw [hS, Finset.sum_product]
      simp only [hτ]
      simp_rw [← Finset.mul_sum, sum_tn_sphere n' hω, mul_one, sum_tn_sphere n hω]

end TentConvergent

/-- The **limit functional** `Λ f = lim_n A v n f` (junk value if the limit does not exist). -/
def Lam (v : ℕ → L2 m) (f : C_c(Xs m, ℝ)) : ℝ := limUnder atTop fun n => A v n f

namespace TentConvergent

variable {v : ℕ → L2 m} (hv : TentConvergent v)

include hv

lemma tendsto_A (f : C_c(Xs m, ℝ)) : Tendsto (fun n => A v n f) atTop (𝓝 (Lam v f)) := by
  obtain ⟨C, hC0, hC⟩ := hv.bound
  have hc : CauchySeq fun n => A v n f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hv.A_cauchy hC f (ε := ε / (2 * (C ^ 2 + 1))) (by positivity)
    refine ⟨n₀, fun n hn n' hn' => ?_⟩
    rw [Real.dist_eq]
    refine (hn₀ n hn n' hn').trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

lemma Lam_add (f g : C_c(Xs m, ℝ)) : Lam v (f + g) = Lam v f + Lam v g :=
  tendsto_nhds_unique (hv.tendsto_A (f + g))
    (((hv.tendsto_A f).add (hv.tendsto_A g)).congr fun n => (hv.A_add n f g).symm)

lemma Lam_smul (c : ℝ) (f : C_c(Xs m, ℝ)) : Lam v (c • f) = c * Lam v f :=
  tendsto_nhds_unique (hv.tendsto_A (c • f))
    (((hv.tendsto_A f).const_mul c).congr fun n => (hv.A_smul n c f).symm)

lemma Lam_nonneg {f : C_c(Xs m, ℝ)} (hf : ∀ z, 0 ≤ f z) : 0 ≤ Lam v f :=
  ge_of_tendsto' (hv.tendsto_A f) fun n => hv.A_nonneg n hf

lemma abs_Lam_le {C : ℝ} (hC : ∀ k, ‖v k‖ ≤ C) (f : C_c(Xs m, ℝ)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z, |f z| ≤ B) : |Lam v f| ≤ C ^ 2 * B :=
  le_of_tendsto' ((continuous_abs.tendsto _).comp (hv.tendsto_A f)) fun n =>
    hv.abs_A_le hC n f hB0 hB

end TentConvergent

/-- `Λ` as a positive linear functional on `C_c(ℝ^m × 𝕊^{m−1}, ℝ)`. -/
def TentConvergent.LamP {v : ℕ → L2 m} (hv : TentConvergent v) : C_c(Xs m, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := Lam v
      map_add' := hv.Lam_add
      map_smul' := fun c f => by rw [hv.Lam_smul, RingHom.id_apply, smul_eq_mul] }
    fun f hf => hv.Lam_nonneg fun z => hf z

lemma TentConvergent.LamP_apply {v : ℕ → L2 m} (hv : TentConvergent v) (f : C_c(Xs m, ℝ)) :
    hv.LamP f = Lam v f := rfl

/-! ### Product functions and the identification of `Λ` -/

/-- The compactly supported function `(x, ω) ↦ g x s ω` on phase space. -/
def prodCc (g : Rm m → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g) (s : Rm m → ℝ)
    (hs : Continuous s) : C_c(Xs m, ℝ) :=
  ⟨⟨fun z => g z.1 * s z.2, (hg.comp continuous_fst).mul
    (hs.comp (continuous_subtype_val.comp continuous_snd))⟩,
    HasCompactSupport.intro (hgs.isCompact.prod isCompact_univ) fun z hz => by
      have : z.1 ∉ tsupport g := fun h => hz ⟨h, Set.mem_univ _⟩
      simp [image_eq_zero_of_notMem_tsupport this]⟩

lemma prodCc_apply (g : Rm m → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g)
    (s : Rm m → ℝ) (hs : Continuous s) (z : Xs m) : prodCc g hg hgs s hs z = g z.1 * s z.2 :=
  rfl

open Classical in
/-- `s` on the sphere, `0` off it. -/
def cS (s : Rm m → ℝ) (y : Rm m) : ℝ := if y ∈ Sph m then s y else 0

lemma sl_prodCc (g : Rm m → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g) (s : Rm m → ℝ)
    (hs : Continuous s) (y : Rm m) : sl (prodCc g hg hgs s hs) y = fun x => cS s y * g x := by
  funext x
  by_cases hy : y ∈ Sph m
  · rw [sl_of_mem _ hy, prodCc_apply, cS, ite_eq_left hy, mul_comm]
  · rw [sl_of_not_mem _ hy, cS, ite_eq_right hy, zero_mul]

/-- **Spherical interpolation**: `|Σⱼ s(ωⱼ) tentⱼ(ω) − s(ω)| ≤ ε` on the sphere at fine scales. -/
lemma abs_sum_cS_sub_le {s : Rm m → ℝ} {ε η : ℝ}
    (hunif : ∀ y ω : Rm m, ‖y‖ = 1 → ‖ω‖ = 1 → dist y ω ≤ η → |s y - s ω| ≤ ε) {n : ℕ}
    (hn : Real.sqrt m * δn n < 1) (hn' : 2 * (Real.sqrt m * δn n) ≤ η) {ω : Rm m}
    (hω : ‖ω‖ = 1) : |∑ j ∈ box (n + 3), cS s (pS n j) * tn n j ω - s ω| ≤ ε := by
  have e : ∑ j ∈ box (n + 3), cS s (pS n j) * tn n j ω - s ω =
      ∑ j ∈ box (n + 3), (cS s (pS n j) - s ω) * tn n j ω := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_tn_sphere n hω, mul_one]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ box (n + 3), |(cS s (pS n j) - s ω) * tn n j ω|
      ≤ ∑ j ∈ box (n + 3), ε * tn n j ω := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (tn_nonneg n j ω)]
        by_cases ht : tn n j ω = 0
        · rw [ht, mul_zero, mul_zero]
        · obtain ⟨hy, hd⟩ := pS_near hn hω ht
          refine mul_le_mul_of_nonneg_right ?_ (tn_nonneg n j ω)
          rw [cS, ite_eq_left hy]
          exact hunif _ _ (mem_sphere_zero_iff_norm.mp hy) hω (hd.trans hn')
    _ = ε := by rw [← Finset.mul_sum, sum_tn_sphere n hω, mul_one]

namespace TentConvergent

variable {v : ℕ → L2 m} (hv : TentConvergent v)

include hv

/-- **Identification on products**: `Λ(g ⊗ s) = LR v g s`. -/
theorem Lam_prodCc {g : Rm m → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g)
    {s : Rm m → ℝ} (hs : Continuous s) : Lam v (prodCc g hg hgs s hs) = LR v g s := by
  obtain ⟨C, hC0, hC⟩ := hv.bound
  obtain ⟨Bg₀, hBg₀⟩ := hgs.exists_bound_of_continuous hg
  set Bg := max Bg₀ 0
  have hBg : ∀ x, |g x| ≤ Bg := fun x => (hBg₀ x).trans (le_max_left _ _)
  have hBg0 : 0 ≤ Bg := le_max_right _ _
  refine tendsto_nhds_unique (hv.tendsto_A _) (Metric.tendsto_atTop.mpr fun ε hε => ?_)
  set ε₁ := ε / (2 * (C ^ 2 * Bg + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_sphere (0 : Rm m) 1).uniformContinuousOn_of_continuous hs.continuousOn) ε₁ hε₁0
  obtain ⟨n₀, hn₀⟩ := eventually_sqrt_mul_δn_lt (m := m) (lt_min (by positivity : 0 < η / 4)
    one_pos)
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hn₀ n hn
  have hmin1 := min_le_left (η / 4) 1
  have hmin2 := min_le_right (η / 4) 1
  have hIc : Continuous fun ω => ∑ j ∈ box (n + 3), cS s (pS n j) * tn n j ω :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_tn n j)
  have eA : A v n (prodCc g hg hgs s hs) =
      LR v g (fun ω => ∑ j ∈ box (n + 3), cS s (pS n j) * tn n j ω) := by
    rw [A, hv.LR_sum_right hg hgs _ (s := fun j ω => cS s (pS n j) * tn n j ω)
      fun j _ => continuous_const.mul (continuous_tn n j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sl_prodCc, hv.LR_smul_left hg hgs _ (continuous_tn n j),
      hv.LR_smul_right hg hgs (continuous_tn n j)]
  rw [Real.dist_eq, eA, ← hv.LR_sub_right hg hgs hIc hs]
  refine (hv.abs_LR_le_bound hC hg hgs hBg0 hBg (hIc.sub hs) hε₁0.le fun ω hω =>
    abs_sum_cS_sub_le (η := η / 2) (fun y ω hy hω hd => ?_) (h1.trans_le hmin2)
      (by linarith) hω)
    |>.trans_lt ?_
  · have := hηε y (mem_sphere_zero_iff_norm.mpr hy) ω (mem_sphere_zero_iff_norm.mpr hω)
      (by linarith)
    rw [Real.dist_eq] at this
    exact this.le
  · rw [← mul_assoc, hε₁, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg C) hBg0]

end TentConvergent

/-! ### The measure -/

/-- The **defect measure** of a `TentConvergent` sequence: the Riesz measure of `Λ`. -/
abbrev TentConvergent.measure {v : ℕ → L2 m} (hv : TentConvergent v) : Measure (Xs m) :=
  RealRMK.rieszMeasure hv.LamP

lemma hasCompactSupport_prod {ψ σ : Rm m → ℂ} (hψs : HasCompactSupport ψ) :
    HasCompactSupport fun z : Xs m => ψ z.1 * σ z.2 :=
  HasCompactSupport.intro (hψs.isCompact.prod isCompact_univ) fun z hz => by
    have : z.1 ∉ tsupport ψ := fun h => hz ⟨h, Set.mem_univ _⟩
    simp [image_eq_zero_of_notMem_tsupport this]

lemma continuous_prod_sph {ψ σ : Rm m → ℂ} (hψ : Continuous ψ) (hσ : Continuous σ) :
    Continuous fun z : Xs m => ψ z.1 * σ z.2 :=
  (hψ.comp continuous_fst).mul (hσ.comp (continuous_subtype_val.comp continuous_snd))

namespace TentConvergent

variable {v : ℕ → L2 m} (hv : TentConvergent v)

include hv

lemma integral_measure (f : C_c(Xs m, ℝ)) : ∫ z, f z ∂hv.measure = Lam v f :=
  RealRMK.integral_rieszMeasure hv.LamP f

/-- **Total mass**: `μ(ℝ^m × 𝕊^{m−1}) ≤ sup ‖v k‖²`. -/
theorem measure_univ_le {C : ℝ} (hC : ∀ k, ‖v k‖ ≤ C) :
    hv.measure Set.univ ≤ ENNReal.ofReal (C ^ 2) := by
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K _ => iSup_le fun hK => ?_
  obtain ⟨f, hf1, -, hfs, hf01⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (Set.disjoint_empty K)
  set F : C_c(Xs m, ℝ) := ⟨f, hfs⟩
  refine (RealRMK.rieszMeasure_le_of_eq_one hv.LamP (f := F) (fun z => (hf01 z).1) hK
    fun z hz => hf1 hz).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hv.LamP_apply]
  refine (le_abs_self _).trans ((hv.abs_Lam_le hC F zero_le_one fun z => ?_).trans_eq
    (mul_one _))
  show |f z| ≤ 1
  rw [abs_of_nonneg (hf01 z).1]
  exact (hf01 z).2

instance isFiniteMeasure : IsFiniteMeasure hv.measure := by
  obtain ⟨C, -, hC⟩ := hv.bound
  exact ⟨(hv.measure_univ_le hC).trans_lt ENNReal.ofReal_lt_top⟩

lemma integrable_prod {ψ σ : Rm m → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hσ : Continuous σ) : Integrable (fun z : Xs m => ψ z.1 * σ z.2) hv.measure :=
  (continuous_prod_sph hψ hσ).integrable_of_hasCompactSupport (hasCompactSupport_prod hψs)

lemma integral_prodCc {g : Rm m → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g)
    {s : Rm m → ℝ} (hs : Continuous s) : ∫ z, g z.1 * s z.2 ∂hv.measure = LR v g s := by
  have := hv.integral_measure (prodCc g hg hgs s hs)
  rwa [hv.Lam_prodCc] at this

/-- **Gérard's limit formula** for a `TentConvergent` sequence:
`⟨v_k, ψ(x) σ(D/|D|) v_k⟩ → ∫ ψ(x) σ(ω) dμ(x, ω)`. -/
theorem tendsto_qf {ψ σ : Rm m → ℂ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hσ : Continuous σ) :
    Tendsto (fun k => qf (v k) ψ σ) atTop (𝓝 (∫ z, ψ z.1 * σ z.2 ∂hv.measure)) := by
  obtain ⟨gr, gi, hgr, hgi, hgrs, hgis, rfl⟩ : ∃ gr gi : Rm m → ℝ, Continuous gr ∧
      Continuous gi ∧ HasCompactSupport gr ∧ HasCompactSupport gi ∧
      ψ = fun x => (gr x : ℂ) + Complex.I * (gi x : ℂ) :=
    ⟨fun x => (ψ x).re, fun x => (ψ x).im, Complex.continuous_re.comp hψ,
      Complex.continuous_im.comp hψ, hψs.comp_left Complex.zero_re,
      hψs.comp_left Complex.zero_im, funext fun x => by simp [Complex.ext_iff]⟩
  obtain ⟨sr, si, hsr, hsi, rfl⟩ : ∃ sr si : Rm m → ℝ, Continuous sr ∧ Continuous si ∧
      σ = fun ω => (sr ω : ℂ) + Complex.I * (si ω : ℂ) :=
    ⟨fun ω => (σ ω).re, fun ω => (σ ω).im, Complex.continuous_re.comp hσ,
      Complex.continuous_im.comp hσ, funext fun ω => by simp [Complex.ext_iff]⟩
  have hB : ∀ g : Rm m → ℝ, Continuous g → HasCompactSupport g → Bdd fun x => (g x : ℂ) :=
    fun g hg hgs => bdd_of_compactSupport (continuous_ofReal_comp hg)
      (hasCompactSupport_ofReal_comp hgs)
  have hsrc := continuous_ofReal_comp hsr
  have hsic := continuous_ofReal_comp hsi
  have hsplit : ∀ g : Rm m → ℝ, ∀ k, qf (v k) (fun x => (g x : ℂ))
      (fun ω => (sr ω : ℂ) + Complex.I * (si ω : ℂ)) =
      qf (v k) (fun x => (g x : ℂ)) (fun ω => (sr ω : ℂ)) +
        Complex.I * qf (v k) (fun x => (g x : ℂ)) (fun ω => (si ω : ℂ)) := fun g k => by
    rw [qf_add_right _ _ (σ₁ := fun ω => (sr ω : ℂ)) (σ₂ := fun ω => Complex.I * (si ω : ℂ))
      hsrc (continuous_const.mul hsic), qf_smul_right _ _ hsic]
  have eq : ∀ k, qf (v k) (fun x => (gr x : ℂ) + Complex.I * (gi x : ℂ))
      (fun ω => (sr ω : ℂ) + Complex.I * (si ω : ℂ)) =
      (qf (v k) (fun x => (gr x : ℂ)) (fun ω => (sr ω : ℂ)) -
        qf (v k) (fun x => (gi x : ℂ)) (fun ω => (si ω : ℂ))) +
      Complex.I * (qf (v k) (fun x => (gr x : ℂ)) (fun ω => (si ω : ℂ)) +
        qf (v k) (fun x => (gi x : ℂ)) (fun ω => (sr ω : ℂ))) := fun k => by
    rw [qf_add_left _ (ψ₁ := fun x => (gr x : ℂ)) (ψ₂ := fun x => Complex.I * (gi x : ℂ))
      (hB gr hgr hgrs) ((hB gi hgi hgis).smul _), qf_smul_left _ (hB gi hgi hgis),
      hsplit gr k, hsplit gi k]
    linear_combination (qf (v k) (fun x => (gi x : ℂ)) (fun ω => (si ω : ℂ))) * Complex.I_sq
  have hI : ∀ g s : Rm m → ℝ, Continuous g → HasCompactSupport g → Continuous s →
      Integrable (fun z : Xs m => g z.1 * s z.2) hv.measure := fun g s hg hgs hs =>
    (prodCc g hg hgs s hs).continuous.integrable_of_hasCompactSupport
      (prodCc g hg hgs s hs).hasCompactSupport
  have e1 : (fun z : Xs m => ((gr z.1 : ℂ) + Complex.I * (gi z.1 : ℂ)) *
      ((sr z.2 : ℂ) + Complex.I * (si z.2 : ℂ))) = fun z =>
      (((gr z.1 * sr z.2 - gi z.1 * si z.2 : ℝ)) : ℂ) +
        Complex.I * ((gr z.1 * si z.2 + gi z.1 * sr z.2 : ℝ) : ℂ) := by
    funext z
    push_cast
    linear_combination ((gi z.1 : ℂ) * (si z.2 : ℂ)) * Complex.I_sq
  have ia := (hI gr sr hgr hgrs hsr).sub (hI gi si hgi hgis hsi)
  have ib := (hI gr si hgr hgrs hsi).add (hI gi sr hgi hgis hsr)
  rw [e1, integral_add ia.ofReal (ib.ofReal.const_mul _), integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal, integral_sub (hI gr sr hgr hgrs hsr) (hI gi si hgi hgis hsi),
    integral_add (hI gr si hgr hgrs hsi) (hI gi sr hgi hgis hsr), hv.integral_prodCc hgr hgrs hsr,
    hv.integral_prodCc hgi hgis hsi, hv.integral_prodCc hgr hgrs hsi,
    hv.integral_prodCc hgi hgis hsr]
  push_cast
  refine Tendsto.congr (fun k => (eq k).symm) ?_
  exact ((hv.tendsto_LR hgr hgrs hsr).sub (hv.tendsto_LR hgi hgis hsi)).add
    (((hv.tendsto_LR hgr hgrs hsi).add (hv.tendsto_LR hgi hgis hsr)).const_mul _)

/-- **Order-zero symbols**: `⟨v_k, Op(a) v_k⟩ → ∫ a₀ dμ` with `a₀` the principal symbol. -/
theorem tendsto_op (a : S0Symbol m) :
    Tendsto (fun k => inner ℂ (v k) (a.op (v k))) atTop
      (𝓝 (∫ z, a.principal z.1 z.2 ∂hv.measure)) := by
  have e : ∀ k, inner ℂ (v k) (a.op (v k)) = ∑ i, qf (v k) (a.χ i) (a.σ i) := fun k => by
    simp only [S0Symbol.op, FunLike.coe_sum, Finset.sum_apply, inner_sum, qf,
      ContinuousLinearMap.comp_apply]
  simp only [S0Symbol.principal]
  rw [integral_finsetSum _ fun i _ => hv.integrable_prod (a.χ_cont i) (a.χ_supp i)
    (a.σ_cont i)]
  exact (tendsto_finsetSum _ fun i _ => hv.tendsto_qf (a.χ_cont i) (a.χ_supp i)
    (a.σ_cont i)).congr fun k => (e k).symm

end TentConvergent

/-! ### Gérard's theorem -/

/-- **Gérard's theorem** (scalar case). A bounded weakly null sequence in `L²(ℝ^m)` has a
subsequence and a finite positive Radon measure `μ` on `ℝ^m × 𝕊^{m−1}`, of mass at most
`sup ‖u_k‖²`, with `⟨u_{φ k}, ψ(x) σ(D/|D|) u_{φ k}⟩ → ∫ ψ(x) σ(ω) dμ(x, ω)` for every continuous
compactly supported `ψ` and continuous `σ`. -/
theorem exists_defectMeasure {u : ℕ → L2 m} (hu : WeaklyNull u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure (Xs m), IsFiniteMeasure μ ∧
      (∀ C, (∀ k, ‖u k‖ ≤ C) → μ Set.univ ≤ ENNReal.ofReal (C ^ 2)) ∧
      ∀ ψ σ : Rm m → ℂ, Continuous ψ → HasCompactSupport ψ → Continuous σ →
        Tendsto (fun k => qf (u (φ k)) ψ σ) atTop (𝓝 (∫ z, ψ z.1 * σ z.2 ∂μ)) := by
  obtain ⟨φ, hφ, hv⟩ := exists_tentConvergent_subseq hu
  exact ⟨φ, hφ, hv.measure, hv.isFiniteMeasure, fun C hC => hv.measure_univ_le fun k => hC _,
    fun ψ σ hψ hψs hσ => hv.tendsto_qf hψ hψs hσ⟩

/-- **Gérard's theorem for order-zero symbols**: along the same subsequence,
`⟨u_{φ k}, Op(a) u_{φ k}⟩ → ∫ a₀ dμ` for every `a ∈ S⁰`. -/
theorem exists_defectMeasure_op {u : ℕ → L2 m} (hu : WeaklyNull u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure (Xs m), IsFiniteMeasure μ ∧
      ∀ a : S0Symbol m, Tendsto (fun k => inner ℂ (u (φ k)) (a.op (u (φ k)))) atTop
        (𝓝 (∫ z, a.principal z.1 z.2 ∂μ)) := by
  obtain ⟨φ, hφ, hv⟩ := exists_tentConvergent_subseq hu
  exact ⟨φ, hφ, hv.measure, hv.isFiniteMeasure, fun a => hv.tendsto_op a⟩

/-! ### Vector-valued sequences -/

/-- The sesquilinear form `⟨x, ψ σ(D) y⟩`. -/
def sf (x y : L2 m) (ψ σ : Rm m → ℂ) : ℂ := inner ℂ x (mulOp ψ (fmult (homExt σ) y))

lemma qf_eq_sf (v : L2 m) (ψ σ : Rm m → ℂ) : qf v ψ σ = sf v v ψ σ := rfl

lemma norm_sf_le (x y : L2 m) {ψ : Rm m → ℂ} (hψ : Bdd ψ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, ‖ψ x‖ ≤ B) {σ : Rm m → ℂ} (hσ : Continuous σ) :
    ‖sf x y ψ σ‖ ≤ ‖x‖ * ‖y‖ * (B * supS σ) := by
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 := (mulOp ψ ∘L fmult (homExt σ)).le_opNorm y
  have h2 : ‖mulOp ψ ∘L fmult (homExt σ)‖ ≤ B * supS σ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_mulOp_le hψ hB0 hB)
      (norm_fmult_homExt_le hσ) (norm_nonneg _) hB0)
  calc ‖x‖ * ‖mulOp ψ (fmult (homExt σ) y)‖ ≤ ‖x‖ * ((B * supS σ) * ‖y‖) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
          (norm_nonneg _)
    _ = ‖x‖ * ‖y‖ * (B * supS σ) := by ring

/-- **Sesquilinear expansion** of the quadratic form of a combination `Σ_α c_α u_α`. -/
lemma qf_sum_smul {N : ℕ} (c : Fin N → ℂ) (u : Fin N → L2 m) (ψ σ : Rm m → ℂ) :
    qf (∑ α, c α • u α) ψ σ = ∑ α, ∑ β, conj (c α) * (c β * sf (u α) (u β) ψ σ) := by
  simp only [qf, sf, map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

/-- **Polarization**: `⟨x, T y⟩ = ¼ (q(x+y) − q(x−y) − i q(x+iy) + i q(x−iy))`. -/
lemma sf_polarization (x y : L2 m) (ψ σ : Rm m → ℂ) :
    sf x y ψ σ = (1 / 4 : ℂ) * (qf (x + y) ψ σ - qf (x - y) ψ σ -
      Complex.I * qf (x + Complex.I • y) ψ σ + Complex.I * qf (x - Complex.I • y) ψ σ) := by
  simp only [qf, sf, map_add, map_sub, map_smul, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  linear_combination (inner ℂ x (mulOp ψ (fmult (homExt σ) y)) * (1 / 2 : ℂ) -
    inner ℂ y (mulOp ψ (fmult (homExt σ) x)) * (1 / 2 : ℂ)) * Complex.I_sq

/-- **Common extraction** for a countable family of bounded complex sequences. -/
lemma exists_subseq_tendsto_family {κ : Type*} [Countable κ] (F : ℕ → κ → ℂ) (R : κ → ℝ)
    (hF : ∀ k p, ‖F k p‖ ≤ R p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ p, ∃ l, Tendsto (fun k => F (φ k) p) atTop (𝓝 l) := by
  have hF' : ∀ k, F k ∈ Set.pi Set.univ fun p => closedBall (0 : ℂ) (R p) :=
    fun k p _ => mem_closedBall_zero_iff.mpr (hF k p)
  obtain ⟨L, -, φ, hφ, hL⟩ :=
    (isCompact_univ_pi fun p => isCompact_closedBall (0 : ℂ) (R p)).tendsto_subseq hF'
  exact ⟨φ, hφ, fun p => ⟨L p, (tendsto_pi_nhds.mp hL) p⟩⟩

/-- A family of sequences whose sesquilinear tent forms all converge. -/
structure FamilyTentConvergent {N : ℕ} (u : Fin N → ℕ → L2 m) : Prop where
  wnull : ∀ α, WeaklyNull (u α)
  conv : ∀ (α β : Fin N) (n : ℕ) (i j : Fin m → ℤ), ∃ l : ℂ,
    Tendsto (fun k => sf (u α k) (u β k) (tc (δn n) i) (tc (δn n) j)) atTop (𝓝 l)

lemma WeaklyNull.sum_smul {N : ℕ} {u : Fin N → ℕ → L2 m} (hu : ∀ α, WeaklyNull (u α))
    (c : Fin N → ℂ) : WeaklyNull fun k => ∑ α, c α • u α k := by
  choose C hC using fun α => (hu α).1
  refine ⟨⟨∑ α, ‖c α‖ * C α, fun k => (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)⟩,
    fun w => ?_⟩
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC α k) (norm_nonneg _)
  · simp only [inner_sum, inner_smul_right]
    simpa using tendsto_finsetSum Finset.univ fun α _ => ((hu α).2 w).const_mul (c α)

/-- Every combination of a `FamilyTentConvergent` family is `TentConvergent`. -/
lemma FamilyTentConvergent.comb {N : ℕ} {u : Fin N → ℕ → L2 m} (hu : FamilyTentConvergent u)
    (c : Fin N → ℂ) : TentConvergent fun k => ∑ α, c α • u α k := by
  refine ⟨WeaklyNull.sum_smul hu.wnull c, fun n i j => ?_⟩
  choose l hl using fun α β => hu.conv α β n i j
  exact ⟨_, (tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ =>
    ((hl α β).const_mul (c β)).const_mul (conj (c α))).congr fun k => (qf_sum_smul _ _ _ _).symm⟩

/-- **Diagonal extraction** for a finite family of weakly null sequences. -/
theorem exists_familyTentConvergent_subseq {N : ℕ} {u : Fin N → ℕ → L2 m}
    (hu : ∀ α, WeaklyNull (u α)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ FamilyTentConvergent fun α k => u α (φ k) := by
  choose C hC0 hC using fun α => (hu α).norm_le
  obtain ⟨φ, hφ, hconv⟩ := exists_subseq_tendsto_family
    (κ := Fin N × Fin N × ℕ × (Fin m → ℤ) × (Fin m → ℤ))
    (fun k p => sf (u p.1 k) (u p.2.1 k) (tc (δn p.2.2.1) p.2.2.2.1) (tc (δn p.2.2.1) p.2.2.2.2))
    (fun p => C p.1 * C p.2.1) fun k p => by
      refine (norm_sf_le _ _ (bdd_tc _ _) zero_le_one (norm_tc_le _ _) (continuous_tc _ _)).trans ?_
      have hs : supS (tc (m := m) (δn p.2.2.1) p.2.2.2.2) ≤ 1 :=
        supS_le zero_le_one fun ω _ => norm_tc_le _ _ ω
      have hs0 := supS_nonneg (tc (m := m) (δn p.2.2.1) p.2.2.2.2)
      calc ‖u p.1 k‖ * ‖u p.2.1 k‖ * (1 * supS (tc (δn p.2.2.1) p.2.2.2.2))
          ≤ C p.1 * C p.2.1 * (1 * 1) := mul_le_mul (mul_le_mul (hC _ k) (hC _ k)
            (norm_nonneg _) (hC0 _)) (by linarith) (by positivity)
            (mul_nonneg (hC0 _) (hC0 _))
        _ = C p.1 * C p.2.1 := by ring
  exact ⟨φ, hφ, fun α => (hu α).comp hφ, fun α β n i j => hconv (α, β, n, i, j)⟩

/-- The `(α, β)` entry `∫ F dμ_{αβ}` of the matrix measure, by polarization of the
positive measures `ν c`. -/
def mInt {N : ℕ} (ν : (Fin N → ℂ) → Measure (Xs m)) (α β : Fin N) (F : Xs m → ℂ) : ℂ :=
  (1 / 4 : ℂ) * (∫ z, F z ∂ν (Pi.single α 1 + Pi.single β 1) -
    ∫ z, F z ∂ν (Pi.single α 1 - Pi.single β 1) -
    Complex.I * ∫ z, F z ∂ν (Pi.single α 1 + Complex.I • Pi.single β 1) +
    Complex.I * ∫ z, F z ∂ν (Pi.single α 1 - Complex.I • Pi.single β 1))

lemma sum_single_add_smul {N : ℕ} (u : Fin N → L2 m) (α β : Fin N) (t : ℂ) :
    ∑ γ, (Pi.single α 1 + t • Pi.single β 1 : Fin N → ℂ) γ • u γ = u α + t • u β := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
    mul_smul, ← Finset.smul_sum, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma sum_single_sub_smul {N : ℕ} (u : Fin N → L2 m) (α β : Fin N) (t : ℂ) :
    ∑ γ, (Pi.single α 1 - t • Pi.single β 1 : Fin N → ℂ) γ • u γ = u α - t • u β := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib,
    mul_smul, ← Finset.smul_sum, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Gérard's theorem** (vector-valued case). For weakly null sequences `u_α` in `L²(ℝ^m)`,
`α < N` (the components of a weakly null sequence in `L²(ℝ^m; ℂ^N)`), there are a subsequence
and finite positive Radon measures `ν c` on `ℝ^m × 𝕊^{m−1}`, `c ∈ ℂ^N`, with

* `⟨Σ c_α u_α, ψ σ(D) Σ c_α u_α⟩ → ∫ ψ σ dν c` along the subsequence, so `c ↦ ν c = c* μ c` is the
  positive semidefinite matrix measure `μ`, and
* `⟨u_α, ψ σ(D) u_β⟩ → ∫ ψ σ dμ_{αβ}` (`mInt`, by polarization), whence
  `⟨u, Op(a) u⟩ → Σ_{αβ} ∫ a_{αβ} dμ_{αβ} = ∫ tr(a dμᵀ)` for matrix-valued order-zero symbols
  (`tendsto_opMatrix`). -/
theorem exists_matrixDefectMeasure {N : ℕ} {u : Fin N → ℕ → L2 m}
    (hu : ∀ α, WeaklyNull (u α)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : (Fin N → ℂ) → Measure (Xs m),
      (∀ c, IsFiniteMeasure (ν c)) ∧
      (∀ (c : Fin N → ℂ) (ψ σ : Rm m → ℂ), Continuous ψ → HasCompactSupport ψ → Continuous σ →
        Tendsto (fun k => qf (∑ α, c α • u α (φ k)) ψ σ) atTop (𝓝 (∫ z, ψ z.1 * σ z.2 ∂ν c))) ∧
      (∀ (α β : Fin N) (ψ σ : Rm m → ℂ), Continuous ψ → HasCompactSupport ψ → Continuous σ →
        Tendsto (fun k => sf (u α (φ k)) (u β (φ k)) ψ σ) atTop
          (𝓝 (mInt ν α β fun z => ψ z.1 * σ z.2))) := by
  obtain ⟨φ, hφ, hfam⟩ := exists_familyTentConvergent_subseq hu
  have hc : ∀ c : Fin N → ℂ, TentConvergent fun k => ∑ α, c α • u α (φ k) := hfam.comb
  refine ⟨φ, hφ, fun c => (hc c).measure, fun c => (hc c).isFiniteMeasure,
    fun c ψ σ hψ hψs hσ => (hc c).tendsto_qf hψ hψs hσ, fun α β ψ σ hψ hψs hσ => ?_⟩
  have key : ∀ (c : Fin N → ℂ) (w : ℕ → L2 m), (∀ k, ∑ γ, c γ • u γ (φ k) = w k) →
      Tendsto (fun k => qf (w k) ψ σ) atTop (𝓝 (∫ z, ψ z.1 * σ z.2 ∂(hc c).measure)) :=
    fun c w hw => ((hc c).tendsto_qf hψ hψs hσ).congr fun k => by rw [hw k]
  have h1 := key (Pi.single α 1 + Pi.single β 1) (fun k => u α (φ k) + u β (φ k)) fun k => by
    simpa using sum_single_add_smul (fun γ => u γ (φ k)) α β 1
  have h2 := key (Pi.single α 1 - Pi.single β 1) (fun k => u α (φ k) - u β (φ k)) fun k => by
    simpa using sum_single_sub_smul (fun γ => u γ (φ k)) α β 1
  have h3 := key (Pi.single α 1 + Complex.I • Pi.single β 1)
    (fun k => u α (φ k) + Complex.I • u β (φ k)) fun k =>
    sum_single_add_smul (fun γ => u γ (φ k)) α β Complex.I
  have h4 := key (Pi.single α 1 - Complex.I • Pi.single β 1)
    (fun k => u α (φ k) - Complex.I • u β (φ k)) fun k =>
    sum_single_sub_smul (fun γ => u γ (φ k)) α β Complex.I
  exact ((((h1.sub h2).sub (h3.const_mul Complex.I)).add (h4.const_mul Complex.I)).const_mul
    (1 / 4 : ℂ)).congr fun k => (sf_polarization _ _ _ _).symm

/-- The vector quantization `(Op(a) u)_α = Σ_β Op(a_{αβ}) u_β` of a matrix of order-zero symbols. -/
def opMatrix {N : ℕ} (a : Fin N → Fin N → S0Symbol m) (u : Fin N → L2 m) (α : Fin N) : L2 m :=
  ∑ β, (a α β).op (u β)

lemma inner_op_eq_sum_sf (a : S0Symbol m) (x y : L2 m) :
    inner ℂ x (a.op y) = ∑ i, sf x y (a.χ i) (a.σ i) := by
  simp only [S0Symbol.op, FunLike.coe_sum, Finset.sum_apply, inner_sum, sf,
    ContinuousLinearMap.comp_apply]

/-- **Matrix symbols**: `⟨u, Op(a) u⟩ → Σ_{αβ} ∫ a_{αβ} dμ_{αβ}` along the subsequence of
`exists_matrixDefectMeasure`. -/
theorem tendsto_opMatrix {N : ℕ} {u : Fin N → ℕ → L2 m} {φ : ℕ → ℕ}
    {ν : (Fin N → ℂ) → Measure (Xs m)}
    (hlim : ∀ (α β : Fin N) (ψ σ : Rm m → ℂ), Continuous ψ → HasCompactSupport ψ →
      Continuous σ → Tendsto (fun k => sf (u α (φ k)) (u β (φ k)) ψ σ) atTop
        (𝓝 (mInt ν α β fun z => ψ z.1 * σ z.2)))
    (a : Fin N → Fin N → S0Symbol m) :
    Tendsto (fun k => ∑ α, inner ℂ (u α (φ k)) (opMatrix a (fun γ => u γ (φ k)) α)) atTop
      (𝓝 (∑ α, ∑ β, ∑ i, mInt ν α β fun z => (a α β).χ i z.1 * (a α β).σ i z.2)) := by
  refine (tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ =>
    tendsto_finsetSum _ fun i _ => hlim α β _ _ ((a α β).χ_cont i) ((a α β).χ_supp i)
      ((a α β).σ_cont i)).congr fun k => ?_
  simp only [opMatrix, inner_sum, inner_op_eq_sum_sf]

end VacuumTransport.Microlocal
