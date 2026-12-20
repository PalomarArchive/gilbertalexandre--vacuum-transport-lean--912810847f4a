module

public import VacuumTransport.Controls.WaveOrder
public import VacuumTransport.Controls.WaveLinearity

/-!
# Four terms of the limiting beat measure
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace VacuumTransport

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate

namespace Beats
open Microlocal

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => 𝓢(EuclideanSpace ℝ (Fin m), ℂ)


open FlatCubic
namespace Mode

variable (i j k : Mode)
variable {e n : EuclideanSpace ℝ (Fin m)}
variable (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
variable (χ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (hm : 3 ≤ m)
  {K : ℤ} (hK : 8 ≤ K) (Ψ : AngularFn m)

lemma sum_hits (f : Mode → Mode → Mode → ℂ) :
    (∑ i, ∑ j, ∑ k, if hit i j k then f i j k else 0) =
      f a b nc + f a nc b + f na nb c + f na c nb := by
  let g (u : Mode × Mode × Mode) := f u.1 u.2.1 u.2.2
  let I : Finset (Mode × Mode × Mode) :=
    {(a,b,nc), (a,nc,b), (na,nb,c), (na,c,nb)}
  have h : (∑ u ∈ I, g u) = f a b nc + f a nc b + f na nb c + f na c nb := by
    simp [I,g,add_assoc]
  rw [← h, ← Finset.univ_inter I, ← Finset.sum_ite_mem (s := Finset.univ)]
  simp only [Fintype.sum_prod_type]
  simp [I,hits,g]

def component (u v : ℂ) (i : Mode) :=
  if i.h = 0 then (i.l:ℂ) * u / (2*Complex.I) else v / 2

def field (e n : E) (χ : S) (u v : ℂ) (r : ℕ) : S :=
  ∑ i : Mode, component u v i • (i.tone e n).wave χ r

def weights (Ψ : AngularFn m) (e n : E) : ℂ :=
  angularTest Ψ.val e n + angularTest Ψ.val e (-n) -
    angularTest Ψ.val (-e) n - angularTest Ψ.val (-e) (-n)

lemma final_sum (e n : E) (u v w u' v' w' Z : ℂ) :
    (∑ i, ∑ j, ∑ k, component u u' i * component v v' j * component w w' k *
      (if hit i j k then angularTest Ψ.val (i.tone e n).v (j.tone e n).v * Z else 0)) =
      u * v' * w' * (Z / (8*Complex.I)) * weights Ψ e n := by
  simp_rw [mul_ite,mul_zero]
  rw [sum_hits]
  simp [component,tone,h,l,slow,rapid,weights]
  ring

end Mode

end Beats

end VacuumTransport
