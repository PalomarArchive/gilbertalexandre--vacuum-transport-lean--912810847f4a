module

public import VacuumTransport.Controls.WaveScales

/-!
# The six signed frequencies of a real three-wave field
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


inductive Mode
  | a | na | b | nb | c | nc
  deriving DecidableEq

namespace Mode

instance : Fintype Mode := ⟨{a,na,b,nb,c,nc},by intro i; cases i <;> simp⟩

def l : Mode → ℤ
  | a | c => 1
  | na | nc => -1
  | _ => 0

def h : Mode → ℤ
  | b | c => 1
  | nb | nc => -1
  | _ => 0

def balance (i j k : Mode) : Prop :=
  i.l + j.l + k.l = 0 ∧ i.h + j.h + k.h = 0

instance (i j k : Mode) : Decidable (balance i j k) := by
  unfold balance
  infer_instance

def hit (i j k : Mode) : Prop := i.h = 0 ∧ j.h ≠ 0 ∧ balance i j k

instance (i j k : Mode) : Decidable (hit i j k) := by
  unfold hit
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem hits : ∀ i j k, hit i j k ↔
    (i,j,k) = (a,b,nc) ∨ (i,j,k) = (a,nc,b) ∨
    (i,j,k) = (na,nb,c) ∨ (i,j,k) = (na,c,nb) := by
  decide

variable (i j k : Mode) (e n : EuclideanSpace ℝ (Fin m))

def tone : Carrier m :=
  if i.h = 0 then slow ((i.l:ℝ) • e)
  else rapid ((i.l:ℝ) • e) ((i.h:ℝ) • n)

lemma frequency (r : ℕ) :
    (i.tone e n).p r = waveNumber ((i.l:ℝ) • e) ((i.h:ℝ) • n) r := by
  unfold tone
  split
  · rename_i hi
    simp [slow,waveNumber,hi]
  · rfl

lemma total :
    (fun r => (i.tone e n).p r + (j.tone e n).p r + (k.tone e n).p r) =
      waveNumber (((i.l+j.l+k.l:ℤ):ℝ) • e) (((i.h+j.h+k.h:ℤ):ℝ) • n) := by
  funext r
  simp only [frequency,waveNumber,Int.cast_add,add_smul,smul_add]
  abel

variable {e n}
variable (he : ‖e‖ = 1) (hn : ‖n‖ = 1)

include he hn

lemma unit : ‖(i.tone e n).v‖ = 1 := by
  cases i <;> simp [tone,h,l,slow,rapid,he,hn]

lemma escape (h : ¬ balance i j k) :
    Tendsto (fun r => (i.tone e n).p r + (j.tone e n).p r + (k.tone e n).p r)
      atTop (cocompact E) := by
  rw [total]
  have he' := norm_ne_zero_iff.mp (show ‖e‖ ≠ 0 by rw [he]; norm_num)
  have hn' := norm_ne_zero_iff.mp (show ‖n‖ ≠ 0 by rw [hn]; norm_num)
  apply waveNumber_escape
  simpa only [smul_eq_zero,he',hn',or_false,Int.cast_eq_zero,balance] using h

end Mode

end Beats

end VacuumTransport
