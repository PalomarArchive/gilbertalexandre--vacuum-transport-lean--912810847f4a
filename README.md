# VacuumTransport

Lean 4 / Mathlib formalization of the finite-dimensional symbol and covariance-ideal algebra (with
accompanying algebraic counterexample witnesses and supporting limit-order bookkeeping) from the
paper *Vacuum transport without a prescribed wavelength*
([doi:10.5281/zenodo.25190471](https://doi.org/10.5281/zenodo.25190471); Hexagon
[2612.03419](https://hexagonmath.org/abs/2612.03419)), packaged for the
[Palomar Registry](https://palomar-registry.org/). Submissions go through the Palomar submission
form at <https://submit.palomar-registry.org/>.

Lean `v4.36.0`, Mathlib `v4.36.0`. No `sorry` in `Solution.lean` or the proof library (only the
deliberate statement placeholders in `Challenge.lean`), no `axiom`, no `native_decide`; every proof
depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Mathematical overview

The paper considers smooth vacuum Lorentzian metrics `g_i` in dimension `m ≥ 4` that converge
locally uniformly to a smooth Lorentzian metric `g`, with first derivatives locally bounded in
`L^p` for some `p > 3`, and no gauge, symmetry, second-derivative or wavelength assumption. It
proves that, along a subsequence, the physical transverse trace of the quadratic microlocal
defect is an even nonnegative measure on null covectors. Its second moment is the Einstein
tensor of `g`, and it is invariant under the null geodesic flow. This is the
Einstein–massless Vlasov forward limit of Burnett's conjecture in this regime.

The analytic proof rests on pointwise algebra of the Einstein `ΓΓ` action Hessian symbol
`P_b(ξ)` at a frozen metric `b`, its subprincipal covariance ideal, and a non-commuting four-limit
schedule. This package proves the symbol/ideal algebra and the explicit Section 6.4 algebraic
counterexample witnesses unconditionally for the Minkowski metric `b = diag(-1, 1, …, 1)` on `ℝ^m`
(and keeps the abstract sequence bookkeeping of the limit schedule as a supporting library module).
Covectors are `Fin m → ℝ` and two-tensors are real `m × m` matrices: Minkowski contractions
(`bdot`, `qb`, `contr`, `trb`, `ipb`) use `b⁻¹ = diag η`, while the operator pairing `frob` and
the normal-equation gauge projection (`edot`, `nsq`, `emv`, `Gproj`, `Rproj`) use the standard
Euclidean/Frobenius inner product.

## Advertised statements

`Challenge.lean` imports only Mathlib and states the 16 theorems below in the namespace
`VacuumTransport.Main`, each with a placeholder `sorry`. `Solution.lean` proves the same 16
statements from the library, and `comparator.json` selects all 16 for `lake comparator`.

| Theorem (`VacuumTransport.Main.`) | Statement | Paper |
|---|---|---|
| `gammaGamma_polarization` | `ggDensity ξ U = ½ Pform ξ U U` (symmetric `U`); `Pform` symmetric; `frob W (Pop ξ U) = Pform ξ U W` (symmetric `W`); `Pop ξ (ξ ⊙ v) = 0` | Lemma 2, (M3) |
| `hessian_eq_neg_raise_trRev_ricci` | `P_b(ξ)U = −(trace-reversed Ric'_b(ξ)U)^♯♯`, inverted linearly for `m ≠ 2` | Lemma 2, §2.1 |
| `kernel_offcone_iff` | `m ≠ 2`, `q_b(ξ) ≠ 0`: `P_b(ξ)U = 0 ↔ ∃ v, U = ξ ⊙ v` | Lemma 3(2) |
| `null_kernel_derivative` | `m ≠ 2`, nonzero null `ξ`, symmetric `U, W ∈ ker P_b(ξ)`: `dP` is the `ξ`-derivative of `Pform`, `U°` is trace-free and `ξ`-transverse, and `D_ζP_b(ξ)(U,W) = −½(2b⁻¹(ξ,ζ))⟨U°,W°⟩_b` | Lemma 3(3), (M4), (M5) |
| `transverse_norm_nonneg_eq_zero_iff` | `ξ 0 ≠ 0`, symmetric `U`: `⟨U°,U°⟩_b ≥ 0`, with equality iff `U = ξ ⊙ v` | Lemma 3 |
| `null_kernel_finrank_six` | in `m = 4` at `ξ4 = (1,1,0,0)`, `{U \| IsSymmM U ∧ P_b(ξ4)U = 0}` is a 6-dimensional subspace | §2.2 |
| `projected_ricci_identity` | `ξ ≠ 0`: `2R_ξ Ric'_b(ξ)U = q_b(ξ)R_ξU`; `R_ξU = 0 ↔ U = ξ ⊙ v`; for symmetric `U`, `R_ξU ⊥_F {ξ ⊙ w}` | Prop. 22, Step 2 |
| `tendsto_q_Rproj_of_tendsto_Pop` | `m ≠ 2`, `ξ ≠ 0`: `P_b(ξ)U_i → 0 ⟹ q_b(ξ)R_ξU_i → 0` along any filter | Prop. 22, Step 2 |
| `null_triangle_collinear` | three null covectors summing to `0` are scalar multiples of one null `l` | Prop. 22, Step 4 |
| `antipodal_second_order` | odd, positively 1-homogeneous `a₁`, `C²` at `l`: `a₁ − Da₁(l) = O(‖ξ ∓ l‖²)` at `±l` | Prop. 22, Step 4 |
| `lorentz_identity` | symmetric `U, W`: `b⁻¹(c,n) a·∂P(n)(U,W) − b⁻¹(a,n) c·∂P(n)(U,W) = −⟨δ_BU, P_b(n)W⟩_F − ⟨δ_BW, P_b(n)U⟩_F` | Lemma 30(2) |
| `psi_mem_covariance_ideal` | `m ≠ 2`, `b⁻¹(e,n) ≠ 0 ∨ q_b(n) ≠ 0 ∨ q_b(e) ≠ 0`: `−½σ v·∂_ξP_b(n) ∈ 𝒥₁+𝒥₂+𝒥₃+𝒥₄` as trilinear forms on symmetric tensors | Lemma 31 |
| `control1_beat` | in `m = 4`, null `e, n` (`b⁻¹(e,n) = −½`) and `H ∈ ker P_b(e)`, `E ∈ ker P_b(n)` kill `𝒥₁..𝒥₃` yet `dP n e E E = 1` and `PsiRed = σ/2` | §6.4, Control 1 |
| `control1_limits` | for `ξ_k = N_k n + L_k e` (`1 ≪ L_k ≪ N_k`), `\|P_b(ξ_k)E\| / \|ξ_k\|² → 0` while `\|P_b(ξ_k)E_{12}\| / N_k → ∞` | §6.4, Control 1 |
| `control2_gap` | `W = c ⊙ dx² ∈ ker P_b(c)` (`c = b₀ + t dx²`) satisfies `P_b(b₀)W = t·P_b(b₀)(dx² ⊙ dx²)`, nonzero for `t ≠ 0` | §6.4, Control 2 |
| `control3_H4` | `H₄(∂_z)δ₀` kills the ideal `(z₁² + z₂²) ℝ[z₁, z₂]` yet `H₄((z₁² − z₂²)²) = 96 ≠ 0` | §6.4, Control 3 |

The Section 6.4 theorems (`control1_beat`, `control1_limits`, `control2_gap`, `control3_H4`) act as
explicit algebraic counterexample witnesses accompanying the covariance-ideal and kernel/symbol
theorems: `control1_beat` shows that at this nonparallel null pair (`b⁻¹(e,n) = −½`), for every
`σ ≠ 0`, `PsiRed n σ` does not belong to `𝒥₁ + 𝒥₂ + 𝒥₃` (so the mixed-test generator `𝒥₄` cannot be
omitted from the general covariance-ideal theorem `psi_mem_covariance_ideal`); `control1_limits`
shows that vanishing of the `|ξ|⁻²`-normalized symbol along a two-scale frequency shift
`ξ_k = N_k n + L_k e` does not imply boundedness of `N_k⁻¹ P_b(ξ_k) E`; `control2_gap` shows that
`ker P_b(b₀ + a)` does not transfer to `ker P_b(b₀)` at any fixed nonzero frequency-norm ratio
`|a|/|b₀| = |t| > 0`; and `control3_H4` shows that annihilating the quadratic radial ideal `(|z|²)`
in `ℝ[z₁, z₂]` does not kill fourth-order point functionals on homogeneous quartics. In
`lorentz_identity`, substituting a linear first-slot vector `a = w(U₁)` into the bilinear
factorization produces trilinear membership in `𝒥₂ + 𝒥₃`. The general `[NeZero m]` declarations are
non-vacuously inhabited for all `m ≥ 3` (at the degenerate specialization `m = 1`, `q_b(x) = -x_0²`
has no nonzero null covectors, so `null_kernel_derivative` has empty domain and
`null_triangle_collinear` holds via `0`).

The definitions these statements mention are restated in `Challenge.lean` verbatim, in the same
order, from `VacuumTransport/Defs.lean`. Comparator requires each to be the very kernel term the
solution uses, and Lean names the auxiliary lemmas it abstracts from definition bodies (for example
the `Nat.AtLeastTwo` proof behind `2 : ℝ`) by their order within a module. That is why all of
these definitions live in one module. The helpers in `VacuumTransport.Spec` phrase the covariance
ideal with Mathlib curried trilinear linear maps; `Solution.lean` bridges them to the library's
`IsTrilinear` predicate via `Bridge.triLin`.

## Library modules

| Module | Content |
|---|---|
| `VacuumTransport.Defs` | Every definition used by the 16 advertised statements (Minkowski contractions, `Pform`, `Pop`, `dP`, linearized Ricci and trace reversal, `U°`, `ggDensity`, `ξ4`, the Euclidean gauge projection, the control witnesses, and the `Spec` covariance-ideal helpers). |
| `VacuumTransport.ActionHessian` | 27 audited theorems: `ΓΓ` polarization, symmetry and gauge invariance, Ricci and trace reversal, off-cone splitting and kernel, null kernel, (M5), positivity, kernel dimension 6. |
| `VacuumTransport.ProjectedRicci` | 19 audited theorems: Euclidean gauge projection (Frobenius-orthogonal on symmetric matrices), projected Ricci identity and transfer, null-triangle collinearity, antipodal cancellation. |
| `VacuumTransport.SubprincipalIdeal` | 13 audited theorems: null-cone pairing of `e·∂_ξP`, high-slot exchange parity, Lorentz bilinear factorization, ideal membership on the three regions of Lemma 31. |
| `VacuumTransport.Counterexamples` | 20 audited theorems: the three algebraic counterexample controls of §6.4. |
| `VacuumTransport.MultiscaleLimits` | 8 audited theorems (supporting library bookkeeping, not included in `comparator.json`): `LimsupLE`, exponent arithmetic, and the four-parameter order of limits from `FlatBandInputs` and `MultiscaleAnalyticalInputs`. |
| `VacuumTransport.AxiomAudit` | `#guard_msgs in #print axioms` for all 87 audited theorems; `lake build` fails if any depends on more than `propext`, `Classical.choice`, `Quot.sound`. |

## Formalization boundary

Lean proves the 16 advertised algebraic and counterexample theorems unconditionally, for the
Minkowski metric only. Several additional algebraic steps are checked by the paper's Python
verifiers rather than in Lean: the torus Ward identity, the metric-derivative case of (M5),
Lemma 30(1), the expansion (M21) and non-diagonal constant metrics. Their broader analytic role in
the PDE proof is argued in the paper. The supporting module `VacuumTransport.MultiscaleLimits`
(excluded from `Challenge.lean` and `comparator.json`) encodes the quantitative outputs of
Propositions 15, 22 and 23, the off-diagonal vanishing and Theorem 32 as abstract sequence
inequalities (including a one-sided `limsup` bound on `|Cubic_i| − |GB D ρ i|` and subsequence
domination on good balls) and checks only the order of limits.

Not formalized anywhere: the harmonic analysis (Mikhlin multipliers, maximal and square-function
inequalities, the paraproduct and band-varying commutator estimates, cap interpolation),
Gérard's defect-measure theorem, the passage from the cubic to (M2), and the final transport
identity `∫ {q, a} dμ = 0`. The analytic argument remains for specialist review.
`formalization.yaml` records every known divergence from the paper.

## Reproduction

```sh
lake exe cache get
lake build                                    # library (with the axiom audit), Challenge, Solution
lake env lean VacuumTransport/AxiomAudit.lean # prints nothing when the audit passes
./scripts/verify-comparator.sh                # local/CI Linux bwrap check (bundled NanoDa + con-ron)
(cd docbuild && MATHLIB_NO_CACHE_ON_UPDATE=1 DISABLE_EQUATIONS=1 DOCGEN_SRC=github \
  lake build VacuumTransport:docs)
```

`scripts/verify-comparator.sh` is a local and CI approximation running `lake comparator` inside
`bwrap` with the toolchain's bundled `nanoda_bin` and `con-ron`; Palomar's protected intake
verification runs its own pinned checker harness independently. On a machine without `bwrap` (such
as macOS), `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` runs
statement comparison together with Lean's kernel and all five `--paranoid` external checkers
(`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`) without the sandbox
(with the toolchain `bin/` and elan `bin/` directories on `PATH`).

`python3 scripts/check-lean-sources.py` and `ruby scripts/validate-formalization.rb` check the
module headers and the metadata. CI (`.github/workflows/ci.yml`) runs all of these.

## License

Apache License 2.0; see `LICENSE`. The paper is licensed CC-BY-4.0.
