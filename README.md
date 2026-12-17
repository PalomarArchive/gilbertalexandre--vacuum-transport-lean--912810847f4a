# VacuumTransport

Lean 4 / Mathlib formalization of the finite-dimensional algebra and the order of limits in the
preprint *Vacuum transport without a prescribed wavelength*
([doi:10.5281/zenodo.25190471](https://doi.org/10.5281/zenodo.25190471)), packaged for the
[Palomar Registry](https://palomar-registry.org/). Submissions go through the Palomar submission
form at <https://submit.palomar-registry.org/>.

Lean `v4.36.0`, Mathlib `v4.36.0`. No `sorry`, no `axiom`, no `native_decide`; every proof
depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Mathematical overview

The preprint considers smooth vacuum Lorentzian metrics `g_i` in dimension `m ≥ 4` that
converge locally uniformly to a smooth metric `g`, with first derivatives locally bounded in
`L^p` for some `p > 3`, and no gauge, symmetry, second-derivative or wavelength assumption. It
proves that, along a subsequence, the physical transverse trace of the quadratic microlocal
defect is an even nonnegative measure on null covectors. Its second moment is the Einstein
tensor of `g`, and it is invariant under the null geodesic flow. This is the
Einstein–massless Vlasov forward limit of Burnett's conjecture in this regime.

The analytic proof rests on pointwise algebra of the Einstein `ΓΓ` action Hessian symbol
`P_b(ξ)` at a frozen metric `b`, and on a delicate order of limits. This package proves that
algebra for the Minkowski metric `b = diag(-1, 1, …, 1)` on `ℝ^m`, and proves the order of
limits from explicitly assumed analytic estimates. Covectors are `Fin m → ℝ`, two-tensors are
real `m × m` matrices, and all contractions use `b⁻¹ = diag η`.

## Advertised statements

`Challenge.lean` imports only Mathlib and states the 18 theorems below in the namespace
`VacuumTransport.Main`, each proved there by `sorry`. `Solution.lean` proves the same statements
from the library, and `comparator.json` lists all 18 for `lake comparator`.

| Theorem (`VacuumTransport.Main.`) | Statement | Preprint |
|---|---|---|
| `gammaGamma_polarization` | `ggDensity ξ U = ½ Pform ξ U U` (symmetric `U`); `Pform` symmetric; `frob W (Pop ξ U) = Pform ξ U W`; `Pop ξ (ξ ⊙ v) = 0` | Lemma 2, (M3) |
| `hessian_eq_neg_raise_trRev_ricci` | `P_b(ξ)U = −(trace-reversed Ric'_b(ξ)U)^♯♯`, inverted for `m ≠ 2` | Lemma 2, §2.1 |
| `kernel_offcone_iff` | `q_b(ξ) ≠ 0`, `m ≠ 2`: `P_b(ξ)U = 0 ↔ U = ξ ⊙ v` | Lemma 3(2) |
| `null_kernel_derivative` | `dP` is the `ξ`-derivative of `Pform`; on the null kernel `U°` is trace-free and transverse and `D_ζP_b(ξ)(U,W) = −½(2b⁻¹(ξ,ζ))⟨U°,W°⟩_b` | Lemma 3(3), (M4), (M5) |
| `transverse_norm_nonneg_eq_zero_iff` | `⟨U°,U°⟩_b ≥ 0`, with equality iff `U` is pure gauge | Lemma 3 |
| `null_kernel_finrank_six` | at `ξ = (1,1,0,0)` the symmetric kernel of `P_b(ξ)` is a 6-dimensional subspace | §2.2 |
| `projected_ricci_identity` | `2R_ξ Ric'_b(ξ)U = q_b(ξ)R_ξU`; `R_ξ` kills exactly the gauge space, orthogonally | Prop. 22, Step 2 |
| `tendsto_q_Rproj_of_tendsto_Pop` | `P_b(ξ)U_i → 0 ⟹ q_b(ξ)R_ξU_i → 0` along any filter | Prop. 22, Step 2 |
| `null_triangle_collinear` | three null covectors summing to `0` are multiples of one null `l` | Prop. 22, Step 4 |
| `antipodal_second_order` | odd, 1-homogeneous, `C²` `a₁`: `a₁ − Da₁(l) = O(‖ξ ∓ l‖²)` at `±l` | Prop. 22, Step 4 |
| `lorentz_identity` | `b⁻¹(c,n) a·∂P(n) − b⁻¹(a,n) c·∂P(n) ∈ 𝒥₂ + 𝒥₃`, explicitly | Lemma 30(2) |
| `psi_mem_covariance_ideal` | on `b⁻¹(e,n) ≠ 0 ∨ q_b(n) ≠ 0 ∨ q_b(e) ≠ 0`, `−½σ v·∂_ξP_b(n) ∈ 𝒥₁+𝒥₂+𝒥₃+𝒥₄` | Lemma 31 |
| `control1_beat` | null `e, n` with `b⁻¹(e,n) = −½`, kernel polarizations `H, E`, beat pairing `1`, reduced pairing `σ/2` | §6.4, Control 1 |
| `control1_limits` | normalized symbol `→ 0` while the unnormalized `(1,2)` entry over `N_k` `→ ∞` | §6.4, Control 1 |
| `control2_gap` | `W = c ⊙ dx²` is gauge for `c`, but `P_b(b₀)W = t·P_b(b₀)(dx² ⊙ dx²) ≠ 0` for `t ≠ 0` | §6.4, Control 2 |
| `control3_H4` | `H₄(∂_z)δ₀` kills the ideal `(z₁² + z₂²)` yet `H₄((z₁² − z₂²)²) = 96` | §6.4, Control 3 |
| `flat_band_limit` | assumed flat-band estimates force `I_i → 0` (order `i → ∞`, `K → ∞`, `δ ↓ 0`) | Lemma 12 (conditional) |
| `cubic_tendsto_zero` | assumed shrinking-ball split and good-ball reduction force `Cubic_i → 0` (adds `Υ → ∞`) | Lemma 14, Prop. 15 (conditional) |

The definitions these statements mention are restated in `Challenge.lean` verbatim, in the same
order, from `VacuumTransport/Defs.lean`. Comparator requires each to be the very kernel term the
solution uses, and Lean names the auxiliary lemmas it abstracts from definition bodies (for
example the `Nat.AtLeastTwo` proof behind `2 : ℝ`) by their order within a module. That is why
all of these definitions live in one module. The helpers in `VacuumTransport.Spec` phrase the
covariance ideal with Mathlib trilinear maps and the flat-band estimates as an explicit
conjunction; `Solution.lean` bridges them to the library's `IsTrilinear` and `FlatBandInputs`.

## Library modules

| Module | Content |
|---|---|
| `VacuumTransport.Defs` | Every definition used by the advertised statements (Minkowski contractions, `Pform`, `Pop`, `dP`, linearized Ricci and trace reversal, `U°`, `ggDensity`, the gauge projection, the control witnesses, `LimsupLE`, and the `Spec` helpers). |
| `VacuumTransport.ActionHessian` | 27 audited theorems: `ΓΓ` polarization, symmetry and gauge invariance, Ricci and trace reversal, off-cone splitting and kernel, null kernel, (M5), positivity, kernel dimension 6. |
| `VacuumTransport.ProjectedRicci` | 19 audited theorems: Euclidean gauge projection, projected Ricci identity and transfer, null-triangle collinearity, antipodal cancellation. |
| `VacuumTransport.SubprincipalIdeal` | 13 audited theorems: null-cone pairing of `e·∂_ξP`, high-slot exchange parity, Lorentz identity, ideal membership on the three regions of Lemma 31. |
| `VacuumTransport.Counterexamples` | 20 audited theorems: the three controls of §6.4. |
| `VacuumTransport.MultiscaleLimits` | 8 audited theorems: exponent arithmetic and the order of limits from the hypothesis structures `FlatBandInputs` and `MultiscaleAnalyticalInputs`. |
| `VacuumTransport.AxiomAudit` | `#guard_msgs in #print axioms` for all 87 audited theorems; `lake build` fails if any depends on more than `propext`, `Classical.choice`, `Quot.sound`. |

## Formalization boundary

Lean proves the algebra above unconditionally, for the Minkowski metric only. Several algebraic
steps are checked instead by the preprint's Python verifiers: the torus Ward identity, the
metric-derivative case of (M5), Lemma 30(1), the expansion (M21) and non-diagonal constant
metrics. `MultiscaleLimits` (and the last two advertised theorems) take the conclusions of
Propositions 15, 22 and 23, the off-diagonal vanishing and the cap bound of Theorem 32 as
hypotheses on abstract real sequences, and derive only the order of limits. The hypotheses are
satisfiable (all sequences zero), so the results are not vacuous, but they are bookkeeping, not
analysis.

Not formalized anywhere: the harmonic analysis (Mikhlin multipliers, maximal and square-function
inequalities, the paraproduct and band-varying commutator estimates, cap interpolation),
Gérard's defect-measure theorem, the passage from the cubic to (M2), and the final transport
identity `∫ {q, a} dμ = 0`. The analytic argument remains for specialist review.
`formalization.yaml` records every known divergence from the preprint.

## Reproduction

```sh
lake exe cache get
lake build                                   # library (with the axiom audit), Challenge, Solution
lake env lean VacuumTransport/AxiomAudit.lean # prints nothing when the audit passes
./scripts/verify-comparator.sh               # Linux with bubblewrap, as Palomar runs it
(cd docbuild && MATHLIB_NO_CACHE_ON_UPDATE=1 DISABLE_EQUATIONS=1 DOCGEN_SRC=github \
  lake build VacuumTransport:docs)
```

On a machine without `bwrap`, `lake comparator --config comparator.json --paranoid
--inadvisably-no-sandbox` runs the same statement comparison, plus Lean's kernel,
`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`, without the sandbox
(the toolchain's `bin/` directory must be on `PATH` for `nanoda_bin`).

`python3 scripts/check-lean-sources.py` and `ruby scripts/validate-formalization.rb` check the
module headers and the metadata. CI (`.github/workflows/ci.yml`) runs all of these.

## License

Apache License 2.0; see `LICENSE`. The preprint is licensed CC-BY-4.0.
