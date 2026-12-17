module

public import VacuumTransport

/-!
# VacuumTransport: proofs of the advertised statements

Each theorem below has exactly the statement of its counterpart in `Challenge.lean` and is proved
from the `VacuumTransport` library by a short bridge. Every definition the statements mention is
the library's own, from `VacuumTransport.Defs`. `lake comparator` checks that the statements and
all definitions they depend on agree with `Challenge.lean`, and that the proofs use only
`propext`, `Classical.choice` and `Quot.sound`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport

/-! ## Bridge from the library's trilinearity predicate to Mathlib trilinear maps -/

namespace Bridge

variable {m : ℕ} [NeZero m]

/-- A form satisfying the library predicate `IsTrilinear`, packaged as a Mathlib trilinear map. -/
def triLin {F : Tri m} (h : IsTrilinear F) : Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] Mat m →ₗ[ℝ] ℝ where
  toFun U :=
    { toFun := fun V =>
        { toFun := fun W => F U V W
          map_add' := fun W W' => h.add₃ U V W W'
          map_smul' := fun r W => h.smul₃ r U V W }
      map_add' := fun V V' => LinearMap.ext fun W => h.add₂ U V V' W
      map_smul' := fun r V => LinearMap.ext fun W => h.smul₂ r U V W }
  map_add' U U' := LinearMap.ext fun V => LinearMap.ext fun W => h.add₁ U U' V W
  map_smul' r U := LinearMap.ext fun V => LinearMap.ext fun W => h.smul₁ r U V W

end Bridge

/-! ## Advertised theorems -/

namespace Main

section Algebra

open Finset Filter Topology Asymptotics

variable {m : ℕ} [NeZero m]

/-- **Lemma 2 / `(M3)`.** Substituting `∂_α g_cd ↦ ξ_α U_cd` into the Einstein `ΓΓ` density gives
`½ P_b(ξ)(U, U)` for symmetric `U`; the polarized symbol is symmetric; the operator `Pop` represents
it under the Frobenius pairing; and it annihilates the gauge tensors `ξ ⊙ v`. -/
theorem gammaGamma_polarization (ξ : Cov m) :
    (∀ U : Mat m, IsSymmM U → ggDensity ξ U = Pform ξ U U / 2) ∧
    (∀ U W : Mat m, Pform ξ U W = Pform ξ W U) ∧
    (∀ U W : Mat m, IsSymmM W → frob W (Pop ξ U) = Pform ξ U W) ∧
    (∀ v : Cov m, Pop ξ (sym ξ v) = 0) := by
  exact ⟨fun U hU => ggDensity_eq_half_Pform ξ hU, Pform_symm ξ,
    fun U W hW => frob_Pop ξ U hW, Pop_gauge ξ⟩

/-- **Hessian = trace-reversed linearized Ricci.** `P_b(ξ) U = −(Ric'_b(ξ)U − ½ tr_b Ric'_b(ξ)U · b)^♯♯`,
and for `m ≠ 2` the linearized Ricci symbol is recovered linearly from `P_b(ξ) U`. -/
theorem hessian_eq_neg_raise_trRev_ricci (ξ : Cov m) (U : Mat m) :
    Pop ξ U = -raise (trRev (Ric ξ U)) ∧
    ((m : ℝ) ≠ 2 → Ric ξ U = -trRevInv (raise (Pop ξ U))) := by
  exact ⟨Pop_eq_neg_raise_trRev_Ric ξ U, fun hm => Ric_eq_neg_trRevInv_raise_Pop hm ξ U⟩

/-- **Off-cone kernel.** For `m ≠ 2` and a non-null covector `ξ` (`q_b(ξ) ≠ 0`), the kernel of
`P_b(ξ)` is exactly the gauge space `𝒢_ξ = {ξ ⊙ v}`. -/
theorem kernel_offcone_iff (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hq : qb ξ ≠ 0) (U : Mat m) :
    Pop ξ U = 0 ↔ ∃ v : Cov m, U = sym ξ v := by
  constructor
  · intro h
    exact ⟨_, kernel_offcone hm hq h⟩
  · rintro ⟨v, rfl⟩
    exact Pop_gauge ξ v

/-- **Null kernel and `(M5)`.** `dP ξ ζ` is the derivative of `t ↦ P_b(ξ + tζ)` at `t = 0`. At a
nonzero null covector `ξ` (`m ≠ 2`), for symmetric `U, W` in `ker P_b(ξ)`, the transverse part
`U°` of `(M4)` is trace-free and `ξ`-transverse, and
`(ζ·∂_ξ P_b)(ξ)(U, W) = −½ (2 b⁻¹(ξ, ζ)) ⟨U°, W°⟩_b`. -/
theorem null_kernel_derivative (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hq : qb ξ = 0) (hξ : ξ ≠ 0)
    {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) (hPU : Pop ξ U = 0) (hPW : Pop ξ W = 0)
    (ζ : Cov m) :
    HasDerivAt (fun t : ℝ => Pform (ξ + t • ζ) U W) (dP ξ ζ U W) 0 ∧
    trb (Ucirc ξ U) = 0 ∧ contr (Ucirc ξ U) ξ = 0 ∧
    dP ξ ζ U W = -(1 / 2) * (2 * bdot ξ ζ) * ipb (Ucirc ξ U) (Ucirc ξ W) := by
  obtain ⟨ht, hc⟩ := Ucirc_trace_transverse hm hq (time_ne_zero_of_null hq hξ) hU hPU
  exact ⟨hasDerivAt_Pform ξ ζ U W, ht, hc, dP_null_kernel hm hq hξ hU hW hPU hPW ζ⟩

/-- **Positive transverse screen norm.** If `ξ 0 ≠ 0` and `U` is symmetric, then
`⟨U°, U°⟩_b ≥ 0`, with equality exactly when `U` is pure gauge `ξ ⊙ v`. -/
theorem transverse_norm_nonneg_eq_zero_iff {ξ : Cov m} (h0 : ξ 0 ≠ 0) {U : Mat m}
    (hU : IsSymmM U) :
    0 ≤ ipb (Ucirc ξ U) (Ucirc ξ U) ∧
    (ipb (Ucirc ξ U) (Ucirc ξ U) = 0 ↔ ∃ v : Cov m, U = sym ξ v) := by
  exact ⟨ipb_Ucirc_nonneg h0 hU, ipb_Ucirc_eq_zero_iff h0 hU⟩

/-- **Projected Ricci identity (Proposition 22, Step 2).** For `ξ ≠ 0`,
`2 R_ξ Ric'_b(ξ) U = q_b(ξ) R_ξ U`; `R_ξ` kills exactly the gauge space, and for symmetric `U` the
image `R_ξ U` is Frobenius-orthogonal to `𝒢_ξ`. -/
theorem projected_ricci_identity {ξ : Cov m} (hξ : ξ ≠ 0) (U : Mat m) :
    (2 : ℝ) • Rproj ξ (Ric ξ U) = qb ξ • Rproj ξ U ∧
    (Rproj ξ U = 0 ↔ ∃ v : Cov m, U = sym ξ v) ∧
    (IsSymmM U → ∀ w : Cov m, frob (Rproj ξ U) (sym ξ w) = 0) := by
  exact ⟨projected_ricci hξ U, Rproj_eq_zero_iff hξ U, fun hU w => frob_Rproj_gauge hξ hU w⟩

/-- **No-division transfer.** For `m ≠ 2` and `ξ ≠ 0`, if `P_b(ξ) U_i → 0` along any filter, then
`q_b(ξ) R_ξ U_i → 0` (no division by `q_b(ξ)` is involved). -/
theorem tendsto_q_Rproj_of_tendsto_Pop (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0)
    {ι : Type*} {l : Filter ι} {U : ι → Mat m}
    (hP : Tendsto (fun i => Pop ξ (U i)) l (𝓝 0)) :
    Tendsto (fun i => qb ξ • Rproj ξ (U i)) l (𝓝 0) := by
  exact _root_.VacuumTransport.tendsto_q_Rproj_of_tendsto_Pop hm hξ hP

/-- **Collinearity of null triangles (Proposition 22, Step 4).** Three null covectors with
`ξ₁ + ξ₂ + ξ₃ = 0` are all multiples of a single null covector `l`. -/
theorem null_triangle_collinear {ξ₁ ξ₂ ξ₃ : Cov m} (h₁ : qb ξ₁ = 0) (h₂ : qb ξ₂ = 0)
    (h₃ : qb ξ₃ = 0) (hs : ξ₁ + ξ₂ + ξ₃ = 0) :
    ∃ l : Cov m, qb l = 0 ∧ ∃ c₁ c₂ c₃ : ℝ, ξ₁ = c₁ • l ∧ ξ₂ = c₂ • l ∧ ξ₃ = c₃ • l := by
  exact _root_.VacuumTransport.null_triangle_collinear h₁ h₂ h₃ hs

/-- **Antipodal second-order cancellation.** If `a₁` is odd, positively `1`-homogeneous and `C²`
at `l`, then subtracting the linear symbol `L = D a₁(l)` leaves a remainder that is
`O(‖ξ − l‖²)` near `l` and `O(‖ξ + l‖²)` near `−l` (the norm is Mathlib's sup norm on
`Fin m → ℝ`, equivalent to the Euclidean norm). -/
theorem antipodal_second_order {a₁ : Cov m → ℝ} {l : Cov m}
    (hodd : ∀ x, a₁ (-x) = -a₁ x) (hhom : ∀ t : ℝ, 0 < t → ∀ x, a₁ (t • x) = t * a₁ x)
    (hc : ContDiffAt ℝ 2 a₁ l) :
    (fun x => a₁ x - fderiv ℝ a₁ l x) =O[𝓝 l] (fun x => ‖x - l‖ ^ 2) ∧
    (fun x => a₁ x - fderiv ℝ a₁ l x) =O[𝓝 (-l)] (fun x => ‖x + l‖ ^ 2) := by
  exact ⟨antipodal_isBigO_plus hhom hc, antipodal_isBigO_minus hodd hhom hc⟩

/-- **Infinitesimal Lorentz identity.** For symmetric `U, W`,
`b⁻¹(c,n) (a·∂_ξ P_b)(n)(U,W) − b⁻¹(a,n) (c·∂_ξ P_b)(n)(U,W)` equals an explicit element of
`𝒥₂ + 𝒥₃`, namely `−⟨δ_B U, P_b(n) W⟩_F − ⟨δ_B W, P_b(n) U⟩_F`. -/
theorem lorentz_identity (a c n : Cov m) {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) :
    bdot c n * dP n a U W - bdot a n * dP n c U W
      = -frob (lvar a c U) (Pop n W) - frob (lvar a c W) (Pop n U) := by
  exact _root_.VacuumTransport.lorentz_identity a c n hU hW

/-- **Lemma 31 (covariance ideal).** For `m ≠ 2`, on each of the three off-diagonal regions
`b⁻¹(e, n) ≠ 0`, `q_b(n) ≠ 0`, `q_b(e) ≠ 0`, the reduced form
`Ψ = σ · (−½)(v·∂_ξ P_b)(n)`, `v = U₁(n♯, ·)`, lies in `𝒥₁ + 𝒥₂ + 𝒥₃ + 𝒥₄`. -/
theorem psi_mem_covariance_ideal (hm : (m : ℝ) ≠ 2) (e n : Cov m) (σ : ℝ)
    (hreg : bdot e n ≠ 0 ∨ qb n ≠ 0 ∨ qb e ≠ 0) :
    Spec.InCovarianceIdeal e n (PsiRed n σ) := by
  have h : InIdeal e n (PsiRed n σ) := by
    rcases hreg with h | h | h
    · exact psi_mem_ideal_of_bdot_ne_zero e n σ h
    · exact psi_mem_ideal_of_qn_ne_zero hm e n σ h
    · exact psi_mem_ideal_of_qe_ne_zero hm e n σ h
  obtain ⟨F₁, F₂, F₃, F₄, ⟨Θ₁, t₁, h₁⟩, ⟨Θ₂, t₂, h₂⟩, ⟨Θ₃, t₃, h₃⟩, j₄, hs⟩ := h
  exact ⟨F₁, F₂, F₃, F₄, ⟨Bridge.triLin t₁, h₁⟩, ⟨Bridge.triLin t₂, h₂⟩,
    ⟨Bridge.triLin t₃, h₃⟩, j₄, hs⟩

end Algebra

section Four

open Filter Topology MvPolynomial

/-- **Null kernel dimension in `m = 4`.** At the null covector `ξ = (1, 1, 0, 0)`, the symmetric
part of `ker P_b(ξ)` is a six-dimensional subspace (four gauge directions plus two transverse
trace-free polarizations). -/
theorem null_kernel_finrank_six :
    qb ξ4 = 0 ∧ ∃ S : Submodule ℝ (Mat 4),
      (S : Set (Mat 4)) = {U | IsSymmM U ∧ Pop ξ4 U = 0} ∧ Module.finrank ℝ S = 6 := by
  exact ⟨qb_ξ4, nullKernel4, rfl, finrank_nullKernel4⟩

/-- **Control 1 (nonparallel three-wave beat), algebra.** `e` and `n` are null with
`b⁻¹(e, n) = −½`; `H ∈ ker P_b(e)` and `E ∈ ker P_b(n)`; the mixed-test beat pairing
`(e·∂_ξ P_b)(n)(E, E)` equals `1`, and the reduced `(M15)` pairing equals `σ/2`. -/
theorem control1_beat :
    qb Control1.e = 0 ∧ qb Control1.n = 0 ∧ bdot Control1.e Control1.n = -(1 / 2) ∧
    Pop Control1.e Control1.H = 0 ∧ Pop Control1.n Control1.E = 0 ∧
    dP Control1.n Control1.e Control1.E Control1.E = 1 ∧
    ∀ σ : ℝ, PsiRed Control1.n σ Control1.H Control1.E Control1.E = σ / 2 := by
  exact ⟨Control1.qb_e, Control1.qb_n, Control1.bdot_e_n, Control1.Pop_e_H, Control1.Pop_n_E,
    Control1.beat_mixed_pairing, Control1.beat_psi_pairing⟩

/-- **Control 1, asymptotics.** Along `0 ≤ L_k ≤ N_k` with `L_k → ∞` and `L_k / N_k → 0`, every
entry of the normalized exact symbol `|P_b(N_k n + L_k e) E| / |N_k n + L_k e|²` tends to `0`,
while the unnormalized `(1, 2)` entry divided by `N_k` tends to `∞`. -/
theorem control1_limits {N L : ℕ → ℝ} (hNpos : ∀ k, 0 < N k) (hLpos : ∀ k, 0 ≤ L k)
    (hLN : ∀ k, L k ≤ N k) (hL : Tendsto L atTop atTop)
    (hratio : Tendsto (fun k => L k / N k) atTop (𝓝 0)) :
    (∀ i j, Tendsto (fun k => |Pop (N k • Control1.n + L k • Control1.e) Control1.E i j| /
      nsq (N k • Control1.n + L k • Control1.e)) atTop (𝓝 0)) ∧
    Tendsto (fun k => |Pop (N k • Control1.n + L k • Control1.e) Control1.E 1 2| / N k)
      atTop atTop := by
  exact Control1.control1_limits hNpos hLpos hLN hL hratio

/-- **Control 2 (fixed-gap failure of high-slot kernel transfer).** `W = c ⊙ dx²` is pure gauge
for `c = b₀ + t dx²`, yet `P_b(b₀) W = t · P_b(b₀)(dx² ⊙ dx²)`, which is nonzero for `t ≠ 0`. -/
theorem control2_gap (t : ℝ) :
    Pop (Control2.c t) (Control2.W t) = 0 ∧
    Pop Control2.b₀ (Control2.W t) = t • Pop Control2.b₀ (sym Control2.dx2 Control2.dx2) ∧
    (t ≠ 0 → Pop Control2.b₀ (Control2.W t) ≠ 0) := by
  exact ⟨Control2.Pop_c_W t, Control2.Pop_b0_W_linear t, Control2.Pop_b0_W_ne_zero⟩

/-- **Control 3 (`H₄(∂_z)δ₀`).** `H₄(∂_z)δ₀` annihilates the whole ideal generated by
`|z|² = z₁² + z₂²`, yet `H₄((z₁² − z₂²)²) = 96 ≠ 0`. -/
theorem control3_H4 :
    (∀ Q : MvPolynomial (Fin 2) ℝ, Control3.H4 ((X 0 ^ 2 + X 1 ^ 2) * Q) = 0) ∧
    Control3.H4 ((X 0 ^ 2 - X 1 ^ 2) ^ 2) = 96 := by
  exact ⟨Control3.H4_kills_ideal, Control3.H4_obstruction⟩

end Four

section Limits

open Filter Topology

/-- **Flat lemma limit.** If the flat-band estimates hold (`m ≥ 1`, `q > m + 1`), then taking
`i → ∞`, then the gap `K → ∞` at fixed cap scale `δ`, then `δ ↓ 0`, forces `I_i → 0`. -/
theorem flat_band_limit {m : ℕ} {q : ℝ} (hm : 1 ≤ m) (hq : (m : ℝ) + 1 < q)
    (I : ℕ → ℝ) (Comp : ℕ → ℕ → ℝ) (Off Diag : ℕ → ℕ → ℝ → ℝ) (Ccomp : ℕ → ℝ) (Cdir Cdiag : ℝ)
    (h : Spec.FlatBandEstimates m q I Comp Off Diag Ccomp Cdir Cdiag) :
    Tendsto I atTop (𝓝 0) := by
  exact flat_cubic_tendsto_zero hm hq
    ⟨I, Comp, Off, Diag, Ccomp, Cdir, Cdiag, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- **Four-parameter limit order (abstract assembly).** For `m ≥ 4`, `p > 3`, `q > m + 1`: suppose
the localized cubic splits, with error `C_bad D^{3/p−1} + C_freeze(D) ρ`, into a good-ball part
`GB D ρ i` at bad-ball threshold `D` (the paper's `Υ`) and radius `ρ`; and suppose every diagonal
good-ball sequence (`ρ_k → 0`, `i_k → ∞` past a threshold) has a subsequence dominated by a flat
cubic satisfying the flat-band estimates. Then `Cubic_i → 0`. The limits are taken in the order
`i → ∞`, then `K → ∞`, then `δ ↓ 0`, then `D → ∞`. -/
theorem cubic_tendsto_zero {m : ℕ} {p q : ℝ} (hm : 4 ≤ m) (hp : 3 < p) (hq : (m : ℝ) + 1 < q)
    (Cubic : ℕ → ℝ) (GB : ℝ → ℝ → ℕ → ℝ) (Cbad : ℝ) (Cfreeze : ℝ → ℝ)
    (ball_split : ∀ D > 0, ∀ ρ > 0,
      LimsupLE (fun i => |Cubic i| - |GB D ρ i|) (Cbad * D ^ (3 / p - 1) + Cfreeze D * ρ))
    (good_ball_flat : ∀ D > 0, ∃ Nthr : ℝ → ℕ, ∀ (ρ : ℕ → ℝ) (i : ℕ → ℕ), (∀ k, 0 < ρ k) →
      Tendsto ρ atTop (𝓝 0) → (∀ k, Nthr (ρ k) ≤ i k) → Tendsto i atTop atTop →
      ∃ (φ : ℕ → ℕ) (I : ℕ → ℝ) (Comp : ℕ → ℕ → ℝ) (Off Diag : ℕ → ℕ → ℝ → ℝ)
        (Ccomp : ℕ → ℝ) (Cdir Cdiag C : ℝ),
        Spec.FlatBandEstimates m q I Comp Off Diag Ccomp Cdir Cdiag ∧ StrictMono φ ∧
        ∀ k, |GB D (ρ (φ k)) (i (φ k))| ≤ C * |I k|) :
    Tendsto Cubic atTop (𝓝 0) := by
  refine _root_.VacuumTransport.cubic_tendsto_zero
    { hm, hp, hq, Cubic, GB, Cbad, Cfreeze, ball_split, good_ball_flat := ?_ }
  intro D hD
  obtain ⟨Nthr, hN⟩ := good_ball_flat D hD
  refine ⟨Nthr, fun ρ i h₁ h₂ h₃ h₄ => ?_⟩
  obtain ⟨φ, I, Comp, Off, Diag, Ccomp, Cdir, Cdiag, C, hF, hφ, hdom⟩ := hN ρ i h₁ h₂ h₃ h₄
  exact ⟨φ, ⟨I, Comp, Off, Diag, Ccomp, Cdir, Cdiag, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2⟩, C, hφ,
    hdom⟩

end Limits

end Main

end VacuumTransport

end
