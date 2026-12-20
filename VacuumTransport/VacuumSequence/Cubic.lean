module

public import VacuumTransport.VacuumSequence.Local
public import VacuumTransport.HarmonicAnalysis.PhysicalMultiplier

/-!
# The localized variational cubic in angular-frequency units
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

local notation "E" => Rm m

/-- The real part of `i a(D)u` for a compact real field. -/
def Cut.A (u : Cut m) (a : E → ℝ) (x : E) : ℝ := (physicalA a u.sch x).re

/-- The physical commutator `[i a(D),c]v`, tested on real fields. -/
def Cut.comm (a : E → ℝ) (c v : Cut m) (x : E) : ℝ :=
  (c.mul v.smooth).A a x - c x * v.A a x

def wAt (w : FI m → Cut m) (x : E) : Mat m := fun i j => w (i,j) x

def gradAt (w : FI m → Cut m) (x : E) : Arr m := fun α i j => (w (i,j)).diff α x

/-- The two terms with the differentiated test in a gradient slot are equal by
paired symmetry. The multiplier is applied to that derivative. -/
def cubicDensity (g : E → Mat m) (a : E → ℝ) (w : FI m → Cut m) (x : E) : ℝ :=
  dCform (g x) (fun i j => (w (i,j)).A a x) (gradAt w x) (gradAt w x) +
    2 * dCform (g x) (wAt w x) (gradAt w x) (fun α i j => ((w (i,j)).diff α).A a x)

/-- The rescaled cubic before or after coefficient freezing. -/
def cubic (g : E → Mat m) (a : E → ℝ) (w : FI m → Cut m) : ℝ :=
  ∫ x, cubicDensity g a w x

end VacuumTransport.Microlocal.VacuumSequence
