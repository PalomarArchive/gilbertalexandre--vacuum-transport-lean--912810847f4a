module

public import VacuumTransport.Microlocal.Operators
public import VacuumTransport.Microlocal.Modulation
public import VacuumTransport.Microlocal.Commutator
public import VacuumTransport.Microlocal.Symbols
public import VacuumTransport.Microlocal.Partition
public import VacuumTransport.Microlocal.DefectMeasure
public import VacuumTransport.Microlocal.Gerard
public import VacuumTransport.Microlocal.Localization
public import VacuumTransport.Microlocal.Theorem1

/-!
# Microlocal analysis on `L²(ℝ^m)`

* `Operators`, `Modulation`, `Commutator`: multiplication operators, Fourier multipliers
  (Plancherel), completely continuous operators, the modulation identity, Rellich compactness
  of `φ χ(D)` and compactness of `[φ, a(D)]` for slowly varying `a`.
* `Symbols`: the class `S⁰` of order-zero symbols `Σᵢ χᵢ(x) σᵢ(ξ/|ξ|)`, `L²` bounds, and the
  symbol calculus modulo completely continuous operators (products, adjoints, commutators).
* `Partition`, `DefectMeasure`, `Gerard`: Gérard's microlocal defect measures, scalar and
  matrix-valued.
* `Localization`: support of defect measures on characteristic sets, in particular the null cone.
* `Theorem1`: localization of the ordinary scalar wave trace. The physical trace and both
  vacuum equations are proved in `VacuumSequence.TheoremOne`.
-/
