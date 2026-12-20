# VacuumTransport

Lean 4 and Mathlib v4.36.0 companion to [Vacuum transport without a prescribed wavelength](https://doi.org/10.5281/zenodo.25190471)
([Hexagon 2612.03419](https://hexagonmath.org/abs/2612.03419)).

[Gilbert Alexandre](https://orcid.org/0009-0000-3969-6226) · [Metadata](formalization.yaml) · [Palomar submission portal](https://submit.palomar-registry.org/)

## Theorem 1

Start with smooth Lorentz metrics on any open coordinate domain of dimension
at least four. Suppose that each metric is Ricci flat, that they converge
locally uniformly to a smooth Lorentz metric and that the first derivatives
are uniformly bounded in Lᵖ on each compact subset for a fixed p > 3.
The limit need not satisfy the vacuum equations. Its Einstein tensor is the
stress of a nonnegative measure on null directions. Its homogeneous degree-two functional
satisfies the weak transport equation for the null Hamiltonian.

In [Challenge](Challenge.lean), read `VacuumConvergence`, `PhysicalTrace`,
`VlasovLaw` and `OverlapLaw` in that order. They define `VacuumTransportLaw`,
the first conjunct of `einstein_hilbert_palatini_expansion_and_cubic_vertex`.
Its proof in [Solution](Solution.lean) is
`vacuum_transport_without_prescribed_wavelength`. The hypotheses contain
no choice of gauge, frequency ratio, second-derivative bound, candidate defect
or asserted limit.

* The result selects a strictly increasing subsequence. On a neighborhood of
  each point, the functions whose differentiated quadratic pairings converge
  equal the selected metric differences. Their positive matrix defect obeys
  the symmetrized principal-symbol constraint. Contracting it with the
  covector derivative of the symbol gives the physical measure. `ScreenTrace`
  identifies this contraction with the nonnegative transverse trace for
  every timelike transversal. It vanishes away from the null cone.
* On Euclidean unit covectors this measure is even, supported on null
  directions and finite over compact subsets of the domain. Both integrands
  in the stress identity are integrable for continuous compactly supported
  symmetric tests. Tracing with the metric gives [zero scalar curvature](VacuumTransport/VacuumSequence/ScalarCurvature.lean)
  at every point. The Poisson bracket is integrable with integral zero for
  smooth tests away from the zero section that have degree one under positive
  dilations and compact spatial support.
* Countably many charts share one subsequence. Each chart can have its
  own exponent pᵢ > 3, with infimum three allowed. The overlap argument
  uses only their common local cubic bound. If their metrics agree under
  a smooth transition on an overlap, integrating degree-two observables
  commutes with cotangent pullback. This formulation accounts for the change
  in Euclidean covector length under a nonlinear coordinate change.

For a countable smooth atlas on a Hausdorff space,
[GlobalTheorem](VacuumTransport/Atlas/GlobalTheorem.lean) glues the selected
chart measures into a unique positive linear functional on the global test
space. It proves independence of the partition, null support, evenness and
both global equations. Uniqueness is relative to those chart measures.

The second conjunct, `Backreaction`, constructs exact vacuum metrics on
all of ℝ⁴ whose smooth limit has Ricci component R₀₀ = 2 at the origin.
[RosenMeasure](VacuumTransport/VacuumSequence/RosenMeasure.lean) identifies
the two antipodal directions and their weights in the original chart.
[RosenGlobal](VacuumTransport/VacuumSequence/RosenGlobal.lean) transports
the measure through a nonlinear coordinate map.
[RosenGlobalMass](VacuumTransport/VacuumSequence/RosenGlobalMass.lean)
shows that its total mass is finite and that every nonempty open set
of positions receives positive mass. No geodesic completeness is claimed.

The third conjunct, `CriticalEndpoint`, concerns the proof at p = 3.
[EndpointControl](VacuumTransport/Controls/EndpointControl.lean) constructs
flat metrics converging to Minkowski space. Their physical defect vanishes
and the cubes of the derivative norms are uniformly integrable. Yet the
L∞ norm of the low-frequency Riesz maximal function tends to infinity.
This rules out the endpoint extension of the first estimate in (M18)
under uniform integrability alone. The transport conclusion at p = 3
remains open.

[WaveLimit](VacuumTransport/Controls/WaveLimit.lean) treats the first
control. Three oscillatory modes satisfy (M12) and give a nonzero
separated trilinear limit for a test whose contracted derivative vanishes
at the high directions. This excludes a decomposition satisfying (M9).
[WaveGrowth](VacuumTransport/Controls/WaveGrowth.lean) computes the
growing term in the forcing component F₁₂ with a uniformly bounded error.

## Which form of Burnett’s conjecture follows

[Burnett’s forward conjecture](https://doi.org/10.1063/1.528594) asks how
effective radiation propagates in a high-frequency vacuum limit. Burnett
assumed a uniform bound on the first derivatives and a weak limit for their
quadratic products. On compact sets that bound implies the Lᵖ hypothesis here
for every finite p. In the smooth-limit regime the theorem gives the forward
conclusion in its homogeneous measure formulation. It extracts the defect
along a subsequence and determines its transport against all degree-one
symbols. It makes no assertion of a density with respect to fibre volume or
of a unique radial spectrum on the full null cone.

[Green and Wald](https://arxiv.org/abs/1011.4920) proved tracelessness and
the weak energy condition for their effective stress. The second moment by
itself leaves the angular distribution undetermined. [Huneau and Luk](https://arxiv.org/abs/1907.10743)
proved transport with U(1) symmetry in elliptic gauge. [Guerra and Teixeira
da Costa](https://arxiv.org/abs/2107.00942) treated the corresponding wave
map homogenization. [Huneau and Luk’s generalized wave coordinate
theorem](https://arxiv.org/abs/2403.03470) dispenses with symmetry and uses
a wavelength-dependent second derivative estimate for the transport step.
Here the atlas is fixed, with no gauge condition. The proof tests the
high-frequency equation with a low-frequency metric factor to retain the
interaction between widely separated bands. The exponent p > 3 makes the
dual exponent p/(p−3) finite in this test. The endpoint remains open in this
argument. [Touati’s multiphase construction](https://arxiv.org/abs/2402.17530)
addresses the reverse question of realizing prescribed null dusts by vacuum
families.

## Reading the proof

The main entry points are
[TheoremOne](VacuumTransport/VacuumSequence/TheoremOne.lean) for extraction
and [ChartTransfer](VacuumTransport/Atlas/ChartTransfer.lean) for overlaps.
The following modules are under [VacuumSequence](VacuumTransport/VacuumSequence)
unless linked separately.

| Step | Where to look |
| --- | --- |
| Pass from arbitrary open domains to local families while preserving the coordinate equations and bounds | `OpenChart`, `ChartCompression`, `ChartRicci`, `ChartEnergy` |
| Derive the symmetrized field equations, (M6), the matrix constraint and stress | `PalatiniAction`, `IntegratedAction`, `M6`, `Defect`, `Stress` |
| Evaluate the tested first variation (M8) and identify its quadratic limit | `M8`, `M8Remainders`, `PrincipalPair`, `PrincipalTransport` |
| Localize at shrinking scales and derive (M9) on good balls | `TileSystem`, `GoodTiles`, `TileSummation`, `CubicConvergence` |
| Convert the physical cubic to a cyclic Fourier integral and sum its comparable and separated bands | [M10Physical](VacuumTransport/HarmonicAnalysis/M10Physical.lean), [M10Assembly](VacuumTransport/HarmonicAnalysis/M10Assembly.lean) |
| Apply the flat limit (M10) to obtain vanishing of the variable-coefficient cubic | `VacuumCubic`, `SeparatedTransport` |
| Pass to general observables, a simultaneous subsequence and a measure on the open domain | `Diagonal`, `Partition`, `Gluing`, `OpenStress`, `OpenTransport`, `OpenBurnett` |
| Compare the physical trace in different coordinates | [Atlas](VacuumTransport/Atlas), in particular `DegreeTwo` and `WeightedPushforward` |

The first five entries of [comparator.json](comparator.json) let a reader
check intermediate claims independently.

1. For a constant Lorentz form given by an invertible frame, both halves of
   (M5), the pure-gauge kernel off the null cone, the transverse screen, physical quotient dimension m(m − 3)/2,
   the projected Ricci operator, the Ward
   identity, (M21) with Euclidean normalization and the smooth covariance ideal off the null diagonal.
   The metric is represented as LᵀηL. Regularity requirements in Theorem 1
   concern the components of the resulting metric.
2. Interpolation, singular integrals, Mikhlin at order ⌊m/2⌋ + 1, two-sided
   Littlewood–Paley, the translated square estimate with its shift dependence
   and its converse. For a countable family the distributional support
   condition and the Lˢ square bound give convergence over finite subsets.
3. Finite-order homogeneous caps, (M13) on arbitrary separated families and
   on an explicit partition, one anisotropic box and quadratic diagonal vanishing. In [HarmonicAnalysis](VacuumTransport/HarmonicAnalysis),
   `DyadicShells`, `ComparableSummation` and `SummedCaploc` perform the sums.
   `HomogeneousCollarCaps` and `HomogeneousCollar` use
   `prop19_homogeneous_M13_cap_partition` for the collar. The first clause,
   `FourthOrder.Control`, explains why a quantitative estimate matters.
   `angularTransport` gives the principal and transport identities for the
   angular limits. The exchange of the two high inputs has an error bounded
   by 2⁻ᴷ times the test norm and the three L³ norms for a gap of K bands.
   The [fourth-order current](VacuumTransport/Controls/AntipodalCurrent.lean)
   satisfies antipodal reality, high-slot exchange, the three principal
   constraints, the mixed identity and null contraction. It takes the value
   48i on an actual metric derivative test. [SingleCap](VacuumTransport/Controls/SingleCap.lean)
   computes the norm 24/δ⁴ on one rescaled cap. This example is excluded
   by the single-cap bound itself.
4. Maximal and Sobolev estimates, countable vector convolution for every
   1 < s < ∞, the Bony commutator (M7), and `mixedEstimates` with the band
   sums in (M20) and (M19).
5. Gérard extraction, including classical Kohn–Nirenberg tests, products,
   adjoints and order-two symbols. The same subsequence works for finite
   matrices. With Mathlib's conjugate-linear first argument the trace
   pairs the matrix symbol with the transposed density. The statement
   includes real antipodal symmetry, a pure-gauge example that
   distinguishes the symmetrized constraint from an ordered one, and a
   localized oscillatory plane wave. The plane wave only tests defect
   extraction. For an exactly Ricci-flat oscillatory example see
   `TimeChange` and `TimeChangeTiles`. That example is a reparametrization
   of Minkowski time and has a nonvanishing first derivative.

The remaining clauses of the sixth entry cover Palatini, the second variation
and its polarization, the uniform remainder, the cubic vertex and the
coordinate Euler–Lagrange equation. The last equation uses a symmetric
variation because a single off-diagonal matrix unit changes only one of
the two symmetric components.

## Reproducing the checks

From this directory with the pinned toolchain and Comparator installed, run

```fish
lake exe cache get
lake build --wfail
lake build Challenge
lake comparator --paranoid
```

The default build checks the library, Solution and the guarded axiom prints.
The separate Mathlib-only [Challenge](Challenge.lean) contains six statement
placeholders as permitted by Palomar Policy v10. It is never imported by the
proofs. [Comparator](comparator.json) compares each statement to its proof in
[Solution](Solution.lean) and permits only `propext`, `Classical.choice` and
`Quot.sound`. The sharded `AxiomAudit` modules check library exports. Solution
checks its own exports. In the full source checkout, run
`python3 -B ../../audit_lean_exports.py` after building to compare the guarded
names with the Lean environment.

Lean 4.36 follows the constants used by each statement and compares their
definitions recursively (`Lake.Check.Compare.loop`). The comparator's
`definition_names` field lists definition holes. It is empty because the
statement file supplies all its definitions.

Sandboxed Comparator needs Linux namespaces. For local six-kernel checks,
the supplied preflight harness adds Nanoda and Con-Ron to its temporary
configuration and runs without OS sandboxing. Only use that mode on trusted
inputs.
