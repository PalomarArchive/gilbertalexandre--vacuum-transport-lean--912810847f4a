module

public import VacuumTransport.VacuumSequence.Local

/-!
# Vacuum sequences on an arbitrary open chart

All coordinate functions are total, with smoothness, vacuum and convergence
required only on the given open set. The bound uses the derivatives of the
metrics themselves as in (M1).
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section
namespace VacuumTransport.Microlocal.VacuumSequence

structure OpenChart (m : ℕ) [NeZero m] (p : ℝ) where
  dom : Set (Rm m)
  isOpen_dom : IsOpen dom
  dim : 4 ≤ m
  g : Rm m → LorentzMetric m
  G : ℕ → Rm m → LorentzMetric m
  reg : ∀ i j, ContDiffOn ℝ ∞ (fun x => (g x).mat i j) dom
  regG : ∀ k i j, ContDiffOn ℝ ∞ (fun x => (G k x).mat i j) dom
  vacuum : ∀ k x, x ∈ dom → ∀ i j, RicF (chart (G k)) (coord m x) i j = 0
  local_uniform : ∀ i j (K : Set (Rm m)), IsCompact K → K ⊆ dom →
    TendstoUniformlyOn (fun k x => (G k x).mat i j) (fun x => (g x).mat i j) atTop K
  gradient : ∀ K : Set (Rm m), IsCompact K → K ⊆ dom → ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ k,
    (∫⁻ x in K, ENNReal.ofReal (arrAbs (dgF (chart (G k)) (coord m x))) ^ p) ≤ L

end VacuumTransport.Microlocal.VacuumSequence
end
