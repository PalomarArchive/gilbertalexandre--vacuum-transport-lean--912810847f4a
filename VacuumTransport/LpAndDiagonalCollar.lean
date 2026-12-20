module

public import VacuumTransport.LpAndDiagonalCollar.LpEstimates
public import VacuumTransport.LpAndDiagonalCollar.DiagonalCollar
public import VacuumTransport.LpAndDiagonalCollar.FourierPDE

/-!
# `L^p` estimates, the diagonal collar and the Schwartz realization of `P_b(D)`

Genuine `MeasureTheory.eLpNorm` proofs of the Lebesgue-space steps of Propositions M12, M13 and M19
(`LpEstimates`); the vanishing of `σ` on both diagonals, bounded cap overlap and the cap-sum assembly
of Theorem diag, which discharges `FlatBandInputs.diag_cap` (`DiagonalCollar`); and `P_b(D)` as a
differential operator on Schwartz functions, its Fourier-multiplier representation and its exact
gauge invariance (`FourierPDE`).
-/
