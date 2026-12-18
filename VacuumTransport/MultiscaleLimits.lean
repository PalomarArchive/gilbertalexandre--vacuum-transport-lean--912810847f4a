module

public import Mathlib

/-!
# Supporting multiscale `ε`–`δ` limit-order bookkeeping

Supporting library module (retained in `VacuumTransport` and `VacuumTransport.AxiomAudit`, but
omitted from the advertised `Challenge.lean` / `comparator.json` selection) formalizing only the
order of limits and exponent arithmetic of the paper. The fields of the two hypothesis structures
below encode, as inequalities on abstract real sequences, the quantitative outputs of the paper's
analytic propositions (Prop. comparable, Prop. BA1, the off-diagonal vanishing of Lemma offdiag
with Props. J123, M21 and M19, the cap bound of Theorem diag, the ball split `(eq:quant)` and
Prop. good); they are not derived from harmonic analysis. Mikhlin's theorem, maximal and
square-function inequalities, the commutator estimates, Gérard's theorem and the passage from the
cubic to `(M2)` appear nowhere in this file, and this module imports only `Mathlib`. No axioms are
introduced; the theorems prove that these abstract sequence bounds, taken in the paper's
non-commuting order (`i → ∞`, then `K → ∞` at fixed `δ`, then `δ ↓ 0`, and finally `D → ∞`, where
`D` is the paper's bad-ball threshold `Υ`), force `Cubic_i → 0`.

* `FlatBandInputs`: comparable bands (with cap scale `δ` and constant depending on `K`), the
  separated split `(BA1)` with direction-transfer error `C_dir 2^{-K}`, the off-diagonal ideal
  part (vanishing as `i → ∞` then `K → ∞` at fixed `δ`), and the diagonal collar bound
  `C_diag δ^{1−(m−1)/(q−2)}` valid once `2^{3−K} ≤ δ`.
* `MultiscaleAnalyticalInputs`: abstract sequence hypotheses encoding the shrinking-ball reduction —
  a one-sided `limsup` bound `limsup_i (|Cubic_i| − |GB D ρ i|) ≤ C_bad D^{3/p−1} + C_freeze(D) ρ`
  and subsequence domination `|GB D ρ_{φ(k)} i_{φ(k)}| ≤ C |I_k|` by a `FlatBandInputs` sequence
  along any positive sequence `ρ_k → 0` and index sequence `i_k → ∞` past a threshold `Nthr(ρ_k)`
  (without formalizing geometric balls, metric freezing, or monotonicity of `ρ_k`).
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace VacuumTransport

/-- `limsup_{i→∞} x_i ≤ c`, in `ε`–`N` filter form: for every `ε > 0`, eventually `x i ≤ c + ε`. -/
def LimsupLE (x : ℕ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, x i ≤ c + ε

/-! ### Exponent arithmetic -/

/-- **Hölder exponent threshold** of the band-varying commutator: for `p > 2`,
`p > 3 ↔ p/(p−2) < p`. -/
theorem holder_exponent_threshold {p : ℝ} (hp : 2 < p) : 3 < p ↔ p / (p - 2) < p := by
  have h2 : 0 < p - 2 := by linarith
  rw [div_lt_iff₀ h2]
  constructor <;> intro h <;> nlinarith

/-- The discarded-ball exponent `3/p − 1` is negative for `p > 3`. -/
theorem bad_exponent_neg {p : ℝ} (hp : 3 < p) : 3 / p - 1 < 0 := by
  have : 3 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
  linarith

/-- The reciprocals of the Hölder exponents `(p/(p−3), p/2, p)` of the forcing term sum to one. -/
theorem holder_triple {p : ℝ} (hp : 3 < p) : 1 / (p / (p - 3)) + 1 / (p / 2) + 1 / p = 1 := by
  have h1 : p ≠ 0 := by linarith
  have h2 : p - 3 ≠ 0 := by linarith
  field_simp; ring

/-- The diagonal cap exponent `1 − (m−1)/(q−2)` is positive for `q > m + 1`. -/
theorem cap_exponent_pos {m : ℕ} {q : ℝ} (hq : (m : ℝ) + 1 < q) (hm : 1 ≤ m) :
    0 < 1 - ((m : ℝ) - 1) / (q - 2) := by
  have hq2 : 0 < q - 2 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                             linarith
  have : ((m : ℝ) - 1) / (q - 2) < 1 := by rw [div_lt_one hq2]; linarith
  linarith

/-- Exact model cap-count identity: for `q > 2` and `δ > 0`, multiplying `δ` by the exact power
`(δ ^ (-(m - 1))) ^ (1 / (q - 2))` gives `δ ^ (1 - (m - 1) / (q - 2))`. -/
theorem cap_count {m : ℕ} {q δ : ℝ} (hq : 2 < q) (hδ : 0 < δ) :
    δ * (δ ^ (-((m : ℝ) - 1))) ^ (1 / (q - 2)) = δ ^ (1 - ((m : ℝ) - 1) / (q - 2)) := by
  have hq2 : q - 2 ≠ 0 := (sub_pos.mpr hq).ne'
  rw [← Real.rpow_mul hδ.le]
  rw [show δ * δ ^ (-((m : ℝ) - 1) * (1 / (q - 2)))
      = δ ^ ((1 : ℝ) + -((m : ℝ) - 1) * (1 / (q - 2))) by rw [Real.rpow_add hδ, Real.rpow_one]]
  congr 1; field_simp [hq2]; ring

/-! ### Small helpers -/

lemma tendsto_zero_of_eventually_abs_le {x : ℕ → ℝ}
    (h : ∀ ε > 0, ∀ᶠ i in atTop, |x i| ≤ ε) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith)] with i hi
  rw [Real.dist_eq, sub_zero]; linarith

/-- For `α > 0` and any `C`, there is `δ ∈ (0, 1]` with `|C| δ^α ≤ η`. -/
lemma exists_small_rpow {α : ℝ} (hα : 0 < α) (C η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ |C| * δ ^ α ≤ η := by
  have hc : ContinuousAt (fun δ : ℝ => |C| * δ ^ α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le))
  have h0 : |C| * (0 : ℝ) ^ α = 0 := by simp [Real.zero_rpow hα.ne']
  have ht : Tendsto (fun δ : ℝ => |C| * δ ^ α) (𝓝[>] 0) (𝓝 0) := by
    have := hc.tendsto; rw [h0] at this; exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |C| * δ ^ α ≤ η ∧ 0 < δ ∧ δ ≤ 1 := by
    filter_upwards [ht.eventually (ge_mem_nhds hη), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with δ h1 h2 h3
    exact ⟨h1, Set.mem_Ioi.mp h2, h3.le⟩
  obtain ⟨δ, h1, h2, h3⟩ := hev.exists
  exact ⟨δ, h2, h3, h1⟩

/-! ### The flat lemma: comparable + separated bands -/

/-- Conclusions of the flat-lemma propositions (Sections 4–6 of the paper), as hypotheses on a
flat cubic sequence `I_i`, gap parameter `K` and cap scale `δ`. -/
structure FlatBandInputs (m : ℕ) (q : ℝ) where
  /-- The flat cubic `I_i = ∫ 𝒱_b(w_i, w_i, A₁ w_i)`. -/
  I : ℕ → ℝ
  /-- Comparable-band part at gap `K`. -/
  Comp : ℕ → ℕ → ℝ
  /-- Off-diagonal ideal part `T_{i,K}((1 − χ_δ)Ψ)`. -/
  Off : ℕ → ℕ → ℝ → ℝ
  /-- Diagonal collar `T_{i,K}(χ_δ Ψ)`. -/
  Diag : ℕ → ℕ → ℝ → ℝ
  Ccomp : ℕ → ℝ
  Cdir : ℝ
  Cdiag : ℝ
  /-- Comparable bands: gauge telescoping, projected Ricci, null triangles and `(M13)`:
  `limsup_i |Comp_{i,K}| ≤ C_comp(K,q) δ^{2−(m−1)/(q−2)}` for every cap scale `δ`. -/
  comp_cap : ∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
    LimsupLE (fun i => |Comp i K|) (Ccomp K * δ ^ (2 - ((m : ℝ) - 1) / (q - 2)))
  /-- Separated bands `(BA1)`: `limsup_i |I_i − Comp_{i,K} − T_{i,K}(Ψ)| ≤ C_dir 2^{−K}`. -/
  sep_split : ∀ K, 8 ≤ K → ∀ δ, 0 < δ → δ ≤ 1 →
    LimsupLE (fun i => |I i - Comp i K - (Off i K δ + Diag i K δ)|) (Cdir * (1 / 2) ^ K)
  /-- Off-diagonal ideal vanishing (Lemma offdiag, Props. J123, M21, M19): `i → ∞` then
  `K → ∞` at fixed `δ`. -/
  off_ideal : ∀ δ, 0 < δ → δ ≤ 1 → ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
    LimsupLE (fun i => |Off i K δ|) ε
  /-- Diagonal cap-interpolation bound, valid once `2^{3−K} ≤ δ`. -/
  diag_cap : ∀ K δ, 0 < δ → δ ≤ 1 → 8 * (1 / 2 : ℝ) ^ K ≤ δ → ∀ i,
    |Diag i K δ| ≤ Cdiag * δ ^ (1 - ((m : ℝ) - 1) / (q - 2))

/-- **Flat lemma limit**: the band estimates, taken as `i → ∞`, then `K → ∞` at fixed `δ`,
then `δ ↓ 0`, force `I_i → 0`. -/
theorem flat_cubic_tendsto_zero {m : ℕ} {q : ℝ} (hm : 1 ≤ m) (hq : (m : ℝ) + 1 < q)
    (F : FlatBandInputs m q) : Tendsto F.I atTop (𝓝 0) := by
  set α := 1 - ((m : ℝ) - 1) / (q - 2) with hα
  have hαpos : 0 < α := cap_exponent_pos hq hm
  have hβpos : 0 < 2 - ((m : ℝ) - 1) / (q - 2) := by linarith
  refine tendsto_zero_of_eventually_abs_le fun ε hε => ?_
  -- (1) δ ↓ 0 last: fix the cap scale so the diagonal collar costs ≤ ε/4
  obtain ⟨δ, hδ0, hδ1, hδdiag⟩ := exists_small_rpow hαpos F.Cdiag (ε / 4) (by linarith)
  -- (2) K → ∞ at fixed δ
  obtain ⟨K₀, hK₀⟩ := F.off_ideal δ hδ0 hδ1 (ε / 8) (by linarith)
  have hgeo : Tendsto (fun K : ℕ => (1 / 2 : ℝ) ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev : ∀ᶠ K : ℕ in atTop, |F.Cdir| * (1 / 2 : ℝ) ^ K ≤ ε / 8 ∧ 8 * (1 / 2 : ℝ) ^ K ≤ δ
      ∧ K₀ ≤ K ∧ 8 ≤ K := by
    have h1 : Tendsto (fun K : ℕ => |F.Cdir| * (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
      simpa using hgeo.const_mul |F.Cdir|
    have h2 : Tendsto (fun K : ℕ => 8 * (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
      simpa using hgeo.const_mul 8
    exact ((h1.eventually (ge_mem_nhds (by linarith))).and
      ((h2.eventually (ge_mem_nhds hδ0)).and
        ((eventually_ge_atTop K₀).and (eventually_ge_atTop 8))))
  obtain ⟨K, hKdir, hKcap, hKK₀, hK8⟩ := hev.exists
  -- (3) comparable bands at this K: an auxiliary cap scale δ' kills them as i → ∞
  obtain ⟨δ', hδ'0, hδ'1, hδ'comp⟩ := exists_small_rpow hβpos (F.Ccomp K) (ε / 8) (by linarith)
  -- (4) i → ∞ first
  filter_upwards [F.comp_cap K hK8 δ' hδ'0 hδ'1 (ε / 8) (by linarith),
    F.sep_split K hK8 δ hδ0 hδ1 (ε / 8) (by linarith),
    hK₀ K hKK₀ (ε / 8) (by linarith)] with i hc hs ho
  have hd := F.diag_cap K δ hδ0 hδ1 hKcap i
  have hcomp : F.Ccomp K * δ' ^ (2 - ((m : ℝ) - 1) / (q - 2)) ≤ ε / 8 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans hδ'comp
  have hdir : F.Cdir * (1 / 2 : ℝ) ^ K ≤ ε / 8 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans hKdir
  have hdiag : F.Cdiag * δ ^ α ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans hδdiag
  have htri : |F.I i| ≤ |F.I i - F.Comp i K - (F.Off i K δ + F.Diag i K δ)| + |F.Comp i K|
      + |F.Off i K δ| + |F.Diag i K δ| := by
    have e : F.I i = (F.I i - F.Comp i K - (F.Off i K δ + F.Diag i K δ)) + F.Comp i K
        + F.Off i K δ + F.Diag i K δ := by ring
    calc |F.I i| = |(F.I i - F.Comp i K - (F.Off i K δ + F.Diag i K δ)) + F.Comp i K
          + F.Off i K δ + F.Diag i K δ| := by rw [← e]
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
  linarith

/-! ### The shrinking-ball reduction and the full triple limit -/

/-- Quantitative output of the localisation step (Section 3 of the paper) together with the
flat-lemma band estimates for every diagonal good-ball sequence. -/
structure MultiscaleAnalyticalInputs (m : ℕ) (p q : ℝ) where
  hm : 4 ≤ m
  hp : 3 < p
  hq : (m : ℝ) + 1 < q
  /-- The localised cubic `I_i` of `(M8)`. -/
  Cubic : ℕ → ℝ
  /-- Good-ball contribution at threshold `D`, radius `ρ`, index `i`. -/
  GB : ℝ → ℝ → ℕ → ℝ
  Cbad : ℝ
  Cfreeze : ℝ → ℝ
  /-- Abstract shrinking-ball split: one-sided `limsup` bound
  `limsup_i (|Cubic i| − |GB D ρ i|) ≤ C_bad D^{3/p−1} + C_freeze(D) ρ` encoding the paper's
  bad-ball (`E_j > D`), metric-freezing (`O_D(ρ)`), and fixed-cutoff errors. -/
  ball_split : ∀ D > 0, ∀ ρ > 0,
    LimsupLE (fun i => |Cubic i| - |GB D ρ i|) (Cbad * D ^ (3 / p - 1) + Cfreeze D * ρ)
  /-- Abstract good-ball reduction: along any positive sequence `ρ_k → 0` and index sequence
  `i_k → ∞` with `i_k ≥ Nthr(ρ_k)`, a subsequence `(ρ_{φ(k)}, i_{φ(k)})` of `GB D` is dominated by
  `C |F.I k|` for some `FlatBandInputs` sequence `F` (abstracting the paper's worst-good-ball
  selection and frozen-metric convergence without encoding geometric balls or monotonicity of `ρ_k`). -/
  good_ball_flat : ∀ D > 0, ∃ Nthr : ℝ → ℕ, ∀ (ρ : ℕ → ℝ) (i : ℕ → ℕ), (∀ k, 0 < ρ k) →
    Tendsto ρ atTop (𝓝 0) → (∀ k, Nthr (ρ k) ≤ i k) → Tendsto i atTop atTop →
    ∃ (φ : ℕ → ℕ) (F : FlatBandInputs m q) (C : ℝ), StrictMono φ ∧
      ∀ k, |GB D (ρ (φ k)) (i (φ k))| ≤ C * |F.I k|

/-- For fixed `D`, the good-ball contribution is eventually small along `i → ∞` for some small
radius `ρ` (pigeonhole/diagonal extraction against the flat lemma). -/
theorem good_ball_small {m : ℕ} {p q : ℝ} (A : MultiscaleAnalyticalInputs m p q) {D : ℝ}
    (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, |A.Cfreeze D| * ρ ≤ ε ∧ ∀ᶠ i in atTop, |A.GB D ρ i| ≤ ε := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) A.hm
  set ρ₀ := ε / (|A.Cfreeze D| + 1) with hρ₀
  have hρ₀pos : 0 < ρ₀ := by positivity
  have hfreeze : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → |A.Cfreeze D| * ρ ≤ ε := by
    intro ρ _ hρ
    calc |A.Cfreeze D| * ρ ≤ |A.Cfreeze D| * ρ₀ := by gcongr
      _ ≤ (|A.Cfreeze D| + 1) * ρ₀ := by nlinarith [abs_nonneg (A.Cfreeze D)]
      _ = ε := by rw [hρ₀]; field_simp
  by_contra hcon
  push Not at hcon
  -- for every admissible radius, the good-ball contribution is frequently large
  have hfreq : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ᶠ i in atTop, ε < |A.GB D ρ i| := by
    intro ρ hρ hρle
    have := hcon ρ hρ (hfreeze ρ hρ hρle)
    simpa [Filter.not_eventually, not_le] using this
  obtain ⟨Nthr, hflat⟩ := A.good_ball_flat D hD
  set ρs : ℕ → ℝ := fun k => ρ₀ / (k + 1) with hρs
  have hρspos : ∀ k, 0 < ρs k := fun k => by positivity
  have hρsle : ∀ k, ρs k ≤ ρ₀ := fun k => by
    simp only [hρs]; rw [div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hρslim : Tendsto ρs atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ρ₀ * (1 / ((k : ℝ) + 1))) atTop (𝓝 (ρ₀ * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ₀
    have h2 : ρs = fun k : ℕ => ρ₀ * (1 / ((k : ℝ) + 1)) := by
      funext k; simp only [hρs]; ring
    rw [h2]; rw [mul_zero] at h1; exact h1
  -- diagonal extraction of indices
  have hsel : ∀ k, ∃ j, max (Nthr (ρs k)) k ≤ j ∧ ε < |A.GB D (ρs k) j| := fun k =>
    (hfreq (ρs k) (hρspos k) (hρsle k)).forall_exists_of_atTop _
  choose is his using hsel
  have histh : ∀ k, Nthr (ρs k) ≤ is k := fun k => le_trans (le_max_left _ _) (his k).1
  have hisinf : Tendsto is atTop atTop :=
    tendsto_atTop_mono (fun k => le_trans (le_max_right _ _) (his k).1) tendsto_id
  obtain ⟨φ, F, C, _, hdom⟩ := hflat ρs is hρspos hρslim histh hisinf
  have hF := flat_cubic_tendsto_zero hm1 A.hq F
  have hsmall : ∀ᶠ k in atTop, C * |F.I k| < ε := by
    by_cases hC : C ≤ 0
    · exact Eventually.of_forall fun k =>
        lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hC (abs_nonneg _)) hε
    · push Not at hC
      have : Tendsto (fun k => C * |F.I k|) atTop (𝓝 (C * |0|)) :=
        (hF.abs).const_mul C
      simp only [abs_zero, mul_zero] at this
      exact this.eventually (gt_mem_nhds hε)
  obtain ⟨k, hk⟩ := hsmall.exists
  have := (his (φ k)).2
  linarith [hdom k]

/-- **Main multiscale theorem**: the localisation and band estimates, executed in the exact
non-commuting order (`i → ∞`, then `K → ∞` at fixed `δ`, then `δ ↓ 0`, finally `D → ∞`), force
`lim_{i→∞} Cubic_i = 0`. -/
theorem cubic_tendsto_zero {m : ℕ} {p q : ℝ} (A : MultiscaleAnalyticalInputs m p q) :
    Tendsto A.Cubic atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_abs_le fun ε hε => ?_
  -- D → ∞ last: the discarded balls cost |C_bad| D^{3/p−1} ≤ ε/4
  have hneg : 0 < 1 - 3 / p := by linarith [bad_exponent_neg A.hp]
  have hlim : Tendsto (fun D : ℝ => |A.Cbad| * D ^ (3 / p - 1)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hneg).const_mul |A.Cbad|
    simpa [show -(1 - 3 / p) = 3 / p - 1 by ring] using this
  obtain ⟨D, hDbad, hDpos⟩ :=
    ((hlim.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).and
      (eventually_gt_atTop 0)).exists
  obtain ⟨ρ, hρ, hρfreeze, hgood⟩ := good_ball_small A hDpos (by linarith : (0 : ℝ) < ε / 4)
  filter_upwards [A.ball_split D hDpos ρ hρ (ε / 8) (by linarith), hgood] with i hi hg
  have h1 : A.Cbad * D ^ (3 / p - 1) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans hDbad
  have h2 : A.Cfreeze D * ρ ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hρ.le).trans hρfreeze
  linarith

end VacuumTransport

end
