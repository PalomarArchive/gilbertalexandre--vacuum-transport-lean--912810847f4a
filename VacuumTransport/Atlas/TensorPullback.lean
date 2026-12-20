module

public import VacuumTransport.Atlas.WeightedGradients

/-!
# Leading gradients of covariant tensor components

The differentiated pullback of a metric perturbation is evaluated
exactly. Derivatives on the cutoff or on either Jacobian factor vanish
in L² because the undifferentiated perturbation converges strongly.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Transition

def entry (M : Mat m) (P Q : FI m) : ℝ := M Q.1 P.1 * M Q.2 P.2

lemma congr_entry (M U : Mat m) (P : FI m) :
    (Mᵀ * U * M) P.1 P.2 = ∑ Q : FI m, entry M P Q * U Q.1 Q.2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, entry, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable (T : Transition m)

lemma entry_smooth (P Q : FI m) :
    ContDiffOn ℝ ∞ (fun y => entry (T.J y) P Q) T.e.source :=
  (T.J_smooth Q.1 P.1).mul (T.J_smooth Q.2 P.2)

variable [NeZero m]

/-- The zeroth-order transformation laws for the background metric
and the actual extracted perturbations on the chart overlap. -/
structure Related (T : Transition m) (X Y : Source m) : Prop where
  metric : ∀ y ∈ T.e.source,
    (Y.H.g y).mat = (T.J y)ᵀ * (X.H.g (T.e y)).mat * T.J y
  components : ∀ᶠ k in atTop, ∀ y ∈ T.e.source, ∀ P,
    Y.field P k y = ∑ Q, (entry (T.J y) P Q : ℂ) * X.field Q k (T.e y)

variable {T} {X Y : Source m}

namespace Test
variable (a : Test T) (X : Source m)

def lead (P Q : FI m) (j : Fin m) (k : ℕ) : L2 m :=
  ∑ i, (((a.mul (T.entry_smooth P Q)).mul (T.J_smooth i j)).pulled
    ((dS (X.field Q k) i).smooth ⊤)).toLp 2

def coef (P Q : FI m) (z : Xs m) := a.weight z.1 * entry (T.J (T.e.symm z.1)) P Q

lemma lead_generated (P Q : FI m) (j : Fin m) :
    T.Generated X Q (fun z => a.coef P Q z * T.A z j) (a.lead X P Q j) := by
  refine (Generated.sum Finset.univ (fun i =>
    Generated.grad ((a.mul (T.entry_smooth P Q)).mul (T.J_smooth i j)) X Q i)).congr ?_
  intro z
  simp only [coef, Test.weight_scale, A_apply, lane, Finset.mul_sum, mul_assoc]

omit [NeZero m] in
lemma coef_supp (P Q : FI m) : T.Supported (a.coef P Q) := by
  have ha := Supported.atom (a.mul (T.entry_smooth P Q)) (continuous_const (y := (1 : ℝ)))
  simpa only [coef, Test.weight_scale, mul_one] using! ha

lemma lead_equiv (P Q : FI m) (j : Fin m) :
    AsymEq (fun k => ((dS ((a.mul (T.entry_smooth P Q)).pulled
        ((X.field Q k).smooth ⊤)) j).toLp 2 : L2 m)) (a.lead X P Q j) := by
  let b := a.mul (T.entry_smooth P Q)
  have h := (b.diff j).tendsto_pulled
    (fun k => (X.field Q k).smooth ⊤)
    (fun k => (X.field Q k).coeFn_toLp 2 volume) (X.vanishes Q)
  unfold AsymEq
  simp only [Test.pulled_L2]
  change Tendsto (fun k => ‖((b.diff j).pulled ((X.field Q k).smooth ⊤)).toLp 2 volume +
    a.lead X P Q j k - a.lead X P Q j k‖) atTop (𝓝 0)
  simp only [add_sub_cancel_right]
  exact tendsto_norm_zero.comp h

end Test

namespace Related

lemma localized (h : T.Related X Y) (a : Test T) (P : FI m) :
    ∀ᶠ k in atTop, a.localize (Y.field P k) =
      ∑ Q, (a.mul (T.entry_smooth P Q)).pulled ((X.field Q k).smooth ⊤) := by
  filter_upwards [h.components] with k hk
  ext y
  simp only [Test.localize_apply, sum_apply, Test.pulled_apply, Test.mul_apply,
    Complex.ofReal_mul]
  by_cases hy : y ∈ T.e.source
  · rw [hk y hy P, Finset.mul_sum]
    simp only [mul_assoc]
  · simp [a.outside hy]

theorem derivatives (h : T.Related X Y) (a : Test T) (P : FI m) (j : Fin m) :
    AsymEq (a.pos Y P j) (fun k => ∑ Q, a.lead X P Q j k) := by
  refine (a.pos_localization Y P j).symm.trans ?_
  refine AsymEq.trans ?_ (AsymEq.sum Finset.univ (fun Q _ => a.lead_equiv X P Q j))
  unfold AsymEq
  apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
  filter_upwards [h.localized a P] with k hk
  have he := congrArg ((SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (Rm m))).comp
    (LineDeriv.lineDerivOpCLM ℝ 𝓢(Rm m, ℂ) (ev j))) hk
  rw [map_sum] at he
  rw [eq_comm, norm_eq_zero, sub_eq_zero]
  exact he

end Related

end Transition

end VacuumTransport.Atlas
