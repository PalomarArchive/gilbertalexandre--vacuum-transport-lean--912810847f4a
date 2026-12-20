module

public import VacuumTransport.Microlocal.GaugeFreeStress
public import VacuumTransport.HarmonicAnalysis.M7Commutator

/-!
# The two variations of the action (Section 2, `prop:M8`)

* `trace_bracket`: the bracket symbol `{P_g, a} = ∂_ξP_g·∂_x a − ∂_xP_g·∂_ξ a` against a
  kernel-valued density: `tr({𝐏, a} D) = −½ {q_g, a} j_g tr_phys(D)` on the cone and `0` off it,
  by both halves of `(M5)` (`bracketForm`, `bracketQ`).
* `two_inner_comm`: for symmetric `L` and skew `𝒜`, `2⟨L h, 𝒜 h⟩ = ⟨[L, 𝒜] h, h⟩`; this is the
  degree-one term of `(M8)` and, with `L = 𝔠`, the skew identity for the `𝔠`-term.
* `M8Expansion.m8`: from the exact degree sorting of `S'_{g+h}[𝒜 h] = 0`, the `(M8)` identity
  `0 = o(1) + ½⟨[L_g, 𝒜] h, h⟩ + ½ ∫ 𝒱_g(h, h, 𝒜h)`, with the untruncated `𝔠`-term made `o(1)` by
  `(M7)` at `(3, 3, 3/2)` (`tendsto_pairing_zero`).
* `GaugeFreeVacuumTransport.transport_limit`: `½⟨[L_g, 𝒜] h, h⟩ → −∫ {q_g, a} dμ_phys` along the
  defect subsequence, with `μ_phys` the exact physical measure of `GaugeFreeStress`.
* `GaugeFreeVacuumTransport.vacuum_transport`: if the cubic tends to zero, both identities of
  `(M2)` hold for `μ_phys`: `∫ G^{ab} v_{ab} dV_g = ∫ ξ^aξ^b v_{ab} dμ_phys` and
  `∫ {q_g, a} dμ_phys = 0`.
* `witness`: a compiled instance (Minkowski background, `h = 0`) showing the hypothesis package is
  consistent.

Inputs kept as structure fields: the degree sorting of the first variation and the vanishing of
its degree-zero and higher-degree parts (`M8Expansion`), the skew bound of the `𝔠`-pairing by the
commutator pairing (`M8Expansion.cPair_le`), `(M7)` itself (`M8Expansion.m7`), and the
principal-symbol limit `⟨[L_g, 𝒜] h, h⟩ → ∫ tr({P_g, a} dM)` (`GaugeFreeVacuumTransport.comm_limit`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Metric
open scoped ENNReal ComplexConjugate ComplexOrder Matrix

noncomputable section

namespace VacuumTransport.Microlocal

variable {m : ℕ}

/-! ### The bracket symbol -/

section Bracket

variable [NeZero m]

/-- The Poisson bracket `{P_b, a}(U, W) = (∂_x a·∂_ξP_b)(ξ)(U, W) − Σ_k ∂_{ξ_k} a (d_bP_b(ξ)[∂_k g])(U, W)`
for the derivative data `ax = ∂_x a`, `aξ = ∂_ξ a`, `gx k = ∂_k g`. -/
def bracketForm (b : LorentzMetric m) (ξ ax aξ : Cov m) (gx : Fin m → Mat m) (U W : Mat m) : ℝ :=
  dP_g b ξ ax U W - ∑ k, aξ k * dMetricP_g b (gx k) ξ U W

/-- The Poisson bracket `{q_b, a} = ∂_ξq·∂_x a − ∂_xq·∂_ξ a`, with `∂_ξq·ζ = 2 b⁻¹(ξ, ζ)` and
`∂_k q = d_bq(ξ)[∂_k g] = −(∂_k g)(ξ♯, ξ♯)`. -/
def bracketQ (b : LorentzMetric m) (ξ ax aξ : Cov m) (gx : Fin m → Mat m) : ℝ :=
  2 * bdot_g b ξ ax - ∑ k, aξ k * dqMetric_g b (gx k) ξ

lemma isBilinArr_bracket (b : LorentzMetric m) (ξ ax aξ : Cov m) {gx : Fin m → Mat m}
    (hgx : ∀ k, IsSymmM (gx k)) : IsBilinArr (bracketForm b ξ ax aξ gx) :=
  (isBilinArr_dP b ξ ax).sub (IsBilinArr.finset_sum _ fun k =>
    (isBilinArr_dMetricP b (hgx k) ξ).const_mul (aξ k))

/-- **`tr({𝐏, a} D) = −½ {q, a} j_b tr(S_T D)` on the cone, `0` off it.** -/
theorem trace_bracket (b : LorentzMetric m) (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0)
    (ax aξ : Cov m) {gx : Fin m → Mat m} (hgx : ∀ k, IsSymmM (gx k)) {T : Cov m}
    (hT : IsTimelike b T) {D : Matrix (FI m) (FI m) ℂ} (hD : D.IsHermitian)
    (hsym : ∀ y, IsSymVec (D *ᵥ y)) (hP : coefMat (Pform_g b ξ) * D = 0) :
    (coefMat (bracketForm b ξ ax aξ gx) * D).trace = if qb_g b ξ = 0 then
      ((-(1 / 2) * bracketQ b ξ ax aξ gx * b.jb : ℝ) : ℂ) * (coefMat (screen b T ξ) * D).trace
      else 0 := by
  split_ifs with hq
  · have hTξ := pairing_ne_zero_of_null_timelike b hq hξ hT
    refine trace_coefMat_eq b ξ hD hsym hP (isBilinArr_bracket b ξ ax aξ hgx)
      (isBilinArr_screen b T ξ) _ fun U W hU hW hPU hPW => ?_
    have e : ∑ k, aξ k * dMetricP_g b (gx k) ξ U W =
        (-(1 / 2) * (b.jb * ipb_g b (Ucirc_g T ξ U) (Ucirc_g T ξ W))) *
          ∑ k, aξ k * dqMetric_g b (gx k) ξ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dMetricP_g_null_kernel b hm hTξ (hgx k) hU hW hPU hPW]
      ring
    rw [bracketForm, e, dP_g_null_kernel b hm hTξ hU hW hPU hPW ax, bracketQ, screen]
    ring
  · have := trace_coefMat_eq b ξ hD hsym hP (isBilinArr_bracket b ξ ax aξ hgx)
      (isBilinArr_screen b T ξ) 0 fun U W hU hW hPU hPW => by
        obtain ⟨v, rfl⟩ := (kernel_offcone_iff_g b ξ hm hq U).mp hPU
        simp [bracketForm, dP_g_gauge b ξ ax v hW hPW, dMetricP_g_gauge b (hgx _) ξ v hW hPW]
    rw [this, Complex.ofReal_zero, zero_mul]

end Bracket

/-! ### Degree one and the skew identity -/

/-- **`2⟨L h, 𝒜 h⟩ = ⟨[L, 𝒜] h, h⟩`** for symmetric `L` and skew `𝒜` on a real inner product space:
the degree-one term `S''_g[h, 𝒜h]` of `(M8)`, and, with `L = 𝔠`, the identity
`2 ∫ 𝔠 ∂h · 𝒜∂h = ∫ ∂h · [𝔠, 𝒜] ∂h`. -/
theorem two_inner_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L A : V →ₗ[ℝ] V) (hL : ∀ x y, inner ℝ (L x) y = inner ℝ x (L y))
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) (h : V) :
    2 * inner ℝ (L h) (A h) = inner ℝ ((L ∘ₗ A - A ∘ₗ L) h) h := by
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, inner_sub_left, hL (A h) h,
    hA (L h) h, real_inner_comm (L h) (A h)]
  ring

/-! ### The `(M8)` expansion -/

/-- **The exact degree sorting of `S'_{g+h_k}[𝒜 h_k] = 0`** (Proposition `prop:M8`):
`deg0 + ½ comm + ½ cubic + higher + cPair = 0`, with `deg0 = S'_g[𝒜h] → 0` (weak convergence),
`comm = ⟨[L_g, 𝒜] h, h⟩` (degree one, `two_inner_comm`), `cubic = ∫ 𝒱_{g(x)}(h, h, 𝒜h)`,
`higher → 0` (terms carrying `h = o_{L^∞}(1)`, needs `p ≥ 3`), and `cPair = ∫ 𝔠 ∂h · 𝒜∂h` the
untruncated `O(h²)` remainder, bounded through the skew identity by the commutator pairing
`Σ ∫ |X_i [𝒜, 𝔠_{ij}] X_j|` with `X = ∂h` and `𝔠 = χ̂𝔠`, which `(M7)` controls. -/
structure M8Expansion (μ : Measure (Rm m)) (ι : Type*) [Fintype ι] where
  deg0 : ℕ → ℝ
  comm : ℕ → ℝ
  cubic : ℕ → ℝ
  higher : ℕ → ℝ
  cPair : ℕ → ℝ
  exact : ∀ k, deg0 k + comm k / 2 + cubic k / 2 + higher k + cPair k = 0
  deg0_lim : Tendsto deg0 atTop (𝓝 0)
  higher_lim : Tendsto higher atTop (𝓝 0)
  A : (Rm m → ℝ) → Rm m → ℝ
  G : (Rm m → ℝ) → Rm m → ℝ
  C : ℝ≥0∞
  C_ne_top : C ≠ ⊤
  S : Set (Rm m → ℝ)
  m7 : CommutatorEstimate μ A G 3 3 (3 / 2) C S
  X : ℕ → ι → Rm m → ℝ
  c : ℕ → ι → ι → Rm m → ℝ
  X_mem : ∀ k i, X k i ∈ S
  c_mem : ∀ k i j, c k i j ∈ S
  X_meas : ∀ k i, AEStronglyMeasurable (X k i) μ
  comm_meas : ∀ k i j, AEStronglyMeasurable (commut A (c k i j) (X k j)) μ
  cPair_le : ∀ k, ENNReal.ofReal |cPair k| ≤
    ∑ i, ∑ j, ∫⁻ x, ‖X k i x * commut A (c k i j) (X k j) x‖ₑ ∂μ
  M : ℝ≥0∞
  M_ne_top : M ≠ ⊤
  X_bdd : ∀ k i, eLpNorm (X k i) 3 μ ≤ M
  c_small : ∀ i j, Tendsto (fun k => eLpNorm (G (c k i j)) 3 μ) atTop (𝓝 0)

namespace M8Expansion

variable {μ : Measure (Rm m)} {ι : Type*} [Fintype ι] (E : M8Expansion μ ι)

/-- The untruncated `𝔠`-term is `o(1)` by `(M7)` at `(3, 3, 3/2)`. -/
theorem cPair_lim : Tendsto E.cPair atTop (𝓝 0) := by
  have hB := tendsto_pairing_zero μ E.C_ne_top E.m7 E.X E.X_mem E.c E.c_mem E.X_meas E.comm_meas
    E.M_ne_top E.X_bdd E.c_small
  have h1 : Tendsto (fun k => ENNReal.ofReal |E.cPair k|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun k => bot_le) E.cPair_le
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at h2
  exact squeeze_zero_norm (fun k => le_of_eq (Real.norm_eq_abs _)) h2

/-- **`(M8)`**: `½⟨[L_g, 𝒜] h, h⟩ + ½ ∫ 𝒱_{g(x)}(h, h, 𝒜h) = o(1)`. -/
theorem m8 : Tendsto (fun k => E.comm k / 2 + E.cubic k / 2) atTop (𝓝 0) := by
  have h := ((E.deg0_lim.add E.higher_lim).add E.cPair_lim).neg
  simp only [add_zero, neg_zero] at h
  refine h.congr fun k => ?_
  have := E.exact k
  linarith

end M8Expansion

/-! ### The transport limit and the bridge to `(M2)` -/

variable [NeZero m]

/-- **Gauge-free vacuum transport** for one transport symbol `a`: the gauge-free data of
Section 2, the derivatives `∂_k g` of the limit metric and `∂_x a`, `∂_ξ a` of the symbol, the
`(M8)` expansion, and the principal-symbol limit
`⟨[L_g, 𝒜] h, h⟩ → ∫ Re tr({P_g, a} dM)` along the defect subsequence. -/
structure GaugeFreeVacuumTransport (m : ℕ) [NeZero m] where
  data : GaugeFreeData m
  gx : Rm m → Fin m → Mat m
  gx_symm : ∀ x k, IsSymmM (gx x k)
  ax : Xs m → Cov m
  aξ : Xs m → Cov m
  N : ℕ
  exp : M8Expansion (volume : Measure (Rm m)) (Fin N)
  comm_limit : Tendsto (fun k => exp.comm (data.MD.φ k)) atTop
    (𝓝 (∫ z, (coefMat (bracketForm (data.g z.1) (cv (z.2 : Rm m)) (ax z) (aξ z) (gx z.1)) *
      data.MD.D z).trace.re ∂data.MD.τ))

namespace GaugeFreeVacuumTransport

variable (V : GaugeFreeVacuumTransport m)

/-- The bracket `{q_g, a}(x, ξ)`. -/
def bracket (z : Xs m) : ℝ :=
  bracketQ (V.data.g z.1) (cv (z.2 : Rm m)) (V.ax z) (V.aξ z) (V.gx z.1)

/-- **The defect limit**: `½⟨[L_g, 𝒜] h, h⟩ → −∫ {q_g, a} dμ_phys` along the defect
subsequence. -/
theorem transport_limit : Tendsto (fun k => V.exp.comm (V.data.MD.φ k) / 2) atTop
    (𝓝 (-∫ z, V.bracket z ∂V.data.muPhys)) := by
  have hpt : ∀ᵐ z ∂V.data.MD.τ, (coefMat (bracketForm (V.data.g z.1) (cv (z.2 : Rm m)) (V.ax z)
      (V.aξ z) (V.gx z.1)) * V.data.MD.D z).trace.re / 2 =
      V.data.physDensity z * -V.bracket z := by
    filter_upwards [V.data.ae_good] with z ⟨hD, hs, hP⟩
    rw [trace_bracket (V.data.g z.1) V.data.dim (cv_ne_zero z) (V.ax z) (V.aξ z) (V.gx_symm z.1)
      (isTimelike_frameTime (V.data.g z.1)) hD.1 hs hP]
    split_ifs with hq
    · obtain ⟨r, -, hre, he⟩ := V.data.physDensity_eq hD hs hP hq
        (isTimelike_frameTime (V.data.g z.1))
      rw [hre, he, ← Complex.ofReal_mul, Complex.ofReal_re, bracket]
      ring
    · simp only [GaugeFreeData.physDensity,
        Set.indicator_of_notMem (show z ∉ V.data.cone from hq), Complex.zero_re, zero_div,
        zero_mul]
  have hval : (∫ z, (coefMat (bracketForm (V.data.g z.1) (cv (z.2 : Rm m)) (V.ax z) (V.aξ z)
      (V.gx z.1)) * V.data.MD.D z).trace.re ∂V.data.MD.τ) / 2 =
      -∫ z, V.bracket z ∂V.data.muPhys := by
    rw [← integral_div, integral_congr_ae hpt, ← integral_neg, GaugeFreeData.muPhys,
      integral_withDensity_eq_integral_toReal_smul V.data.measurable_physDensity.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [V.data.ae_physDensity_nonneg] with z hz
    simp only [ENNReal.toReal_ofReal hz, smul_eq_mul, mul_neg]
  rw [← hval]
  exact V.comm_limit.div_const 2

/-- **Both identities of `(M2)` for `μ_phys`** once the cubic of `(M8)` vanishes:
`∫ G^{ab}(g) v_{ab} dV_g = ∫ ξ^aξ^b v_{ab} dμ_phys` for every continuous compactly supported
symmetric `v`, and `∫ {q_g, a} dμ_phys = 0`. -/
theorem vacuum_transport (hcubic : Tendsto V.exp.cubic atTop (𝓝 0)) :
    (∀ v : Rm m → Mat m, Continuous v → HasCompactSupport v → (∀ x, IsSymmM (v x)) →
      V.data.einstein v = ∫ z, -dqMetric_g (V.data.g z.1) (v z.1) (cv (z.2 : Rm m))
        ∂V.data.muPhys) ∧
    ∫ z, V.bracket z ∂V.data.muPhys = 0 := by
  refine ⟨fun v hv hvs hvsym => V.data.stress_identity hv hvs hvsym, ?_⟩
  have h1 := V.exp.m8.comp V.data.MD.mono.tendsto_atTop
  have h2 := (hcubic.comp V.data.MD.mono.tendsto_atTop).div_const 2
  have h3 := h1.sub h2
  simp only [zero_div, sub_zero] at h3
  have h4 := tendsto_nhds_unique V.transport_limit (h3.congr fun k => by
    simp only [Function.comp_apply]; ring)
  linarith

end GaugeFreeVacuumTransport

/-! ### A compiled witness -/

section Witness

open SchwartzMap

lemma dS_zero {m : ℕ} [NeZero m] (α : Fin m) : dS (0 : 𝓢(Rm m, ℂ)) α = 0 := by
  simp [dS, LineDeriv.lineDerivOp_zero]

lemma toLp_schwartz_zero {m : ℕ} [NeZero m] : (0 : 𝓢(Rm m, ℂ)).toLp 2 = (0 : L2 m) := by
  rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_zero]

lemma commut_zero_op (c v : Rm 4 → ℝ) : commut (fun _ : Rm 4 → ℝ => (0 : Rm 4 → ℝ)) c v = 0 := by
  funext x; simp [commut]

/-- The gauge-free data of the Minkowski metric with `h = 0` in four dimensions. -/
def witnessData : GaugeFreeData 4 where
  g := fun _ => minkowskiMetric
  inv_cont := continuous_const
  mat_cont := continuous_const
  jb_cont := continuous_const
  dim := by norm_num
  h := fun _ _ => 0
  h_symm := fun _ _ _ => rfl
  h_L2 := fun _ => by simp [toLp_schwartz_zero]
  dh_bdd := fun _ _ => ⟨_, fun _ => le_rfl⟩
  Ck := fun _ _ α β P Q => coefB (minkowskiMetric : LorentzMetric 4).inv
    (minkowskiMetric : LorentzMetric 4).jb α β P Q
  Ck_cont := fun _ _ _ _ _ => continuous_const
  Ck_unif := ⟨fun _ => 0, tendsto_const_nhds, fun _ _ _ _ _ _ => by simp⟩
  m6 := fun _ _ _ _ _ _ _ _ => by simp [dS_zero, toLp_schwartz_zero, sf]
  einstein := fun _ => 0
  first_var := fun _ _ _ _ => by simp [dS_zero, toLp_schwartz_zero, sf]

/-- The trivial `(M8)` expansion (`𝒜 = 0`). -/
def witnessExp : M8Expansion (volume : Measure (Rm 4)) (Fin 1) where
  deg0 := 0
  comm := 0
  cubic := 0
  higher := 0
  cPair := 0
  exact := fun _ => by simp
  deg0_lim := tendsto_const_nhds
  higher_lim := tendsto_const_nhds
  A := fun _ => 0
  G := fun _ => 0
  C := 0
  C_ne_top := ENNReal.zero_ne_top
  S := Set.univ
  m7 := fun c _ v _ => by simp [commut_zero_op c v]
  X := fun _ _ => 0
  c := fun _ _ _ => 0
  X_mem := fun _ _ => Set.mem_univ _
  c_mem := fun _ _ _ => Set.mem_univ _
  X_meas := fun _ _ => aestronglyMeasurable_const
  comm_meas := fun _ _ _ => by rw [commut_zero_op]; exact aestronglyMeasurable_const
  cPair_le := fun _ => by simp
  M := 0
  M_ne_top := ENNReal.zero_ne_top
  X_bdd := fun _ _ => by simp
  c_small := fun _ _ => by simp

lemma bracketForm_zero (b : LorentzMetric 4) (ξ : Cov 4) (U W : Mat 4) :
    bracketForm b ξ 0 0 0 U W = 0 := by
  have hb := isBilin_dP_g b U W
  have : dP_g b ξ 0 U W = 0 := by
    have := hb.smul_right 0 ξ 0
    rwa [zero_smul, zero_mul] at this
  simp [bracketForm, this]

/-- **The compiled witness**: Minkowski background, `h = 0`, `a`-derivatives `0`. -/
def witness : GaugeFreeVacuumTransport 4 where
  data := witnessData
  gx := fun _ _ => 0
  gx_symm := fun _ _ _ _ => rfl
  ax := fun _ => 0
  aξ := fun _ => 0
  N := 1
  exp := witnessExp
  comm_limit := by
    have : ∀ z : Xs 4, coefMat (bracketForm (witnessData.g z.1) (cv (z.2 : Rm 4)) 0 0 0) = 0 :=
      fun z => by ext P Q; simp [coefMat, bracketForm_zero]
    show Tendsto (fun _ => (0 : ℝ)) atTop (𝓝 (∫ z, (coefMat (bracketForm (witnessData.g z.1)
      (cv (z.2 : Rm 4)) 0 0 0) * witnessData.MD.D z).trace.re ∂witnessData.MD.τ))
    simp only [this, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, integral_zero]
    exact tendsto_const_nhds

/-- Both identities of `(M2)` hold for the witness. -/
theorem witness_transport :
    ∫ z, witness.bracket z ∂witness.data.muPhys = 0 :=
  (witness.vacuum_transport tendsto_const_nhds).2

end Witness

end VacuumTransport.Microlocal
