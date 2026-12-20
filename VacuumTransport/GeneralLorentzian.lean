module

public import VacuumTransport.GeneralLorentzian.Algebra
public import VacuumTransport.GeneralLorentzian.Symbol
public import VacuumTransport.GeneralLorentzian.Polarization
public import VacuumTransport.GeneralLorentzian.Covariance
public import VacuumTransport.GeneralLorentzian.Metric
public import VacuumTransport.GeneralLorentzian.API
public import VacuumTransport.GeneralLorentzian.Null
public import VacuumTransport.GeneralLorentzian.Ideal
public import VacuumTransport.GeneralLorentzian.PathDeriv
public import VacuumTransport.GeneralLorentzian.MetricDerivative

/-!
# Arbitrary constant Lorentzian metrics

The Hessian layer for an arbitrary constant Lorentzian metric `b` in dimension `m`: the symbol
over any symmetric inverse metric (`Algebra`, `Symbol`, `Polarization`), `GL(m)` covariance
(`Covariance`), `LorentzMetric` with its orthonormal frame and a non-diagonal witness (`Metric`),
the `b`-indexed API and covariance theorems (`API`), the null cone (`Null`), the Lorentz identity and
off-diagonal ideal (`Ideal`), and the metric derivative with Lemma cov(1) and `(M5)`
(`PathDeriv`, `MetricDerivative`).
-/
