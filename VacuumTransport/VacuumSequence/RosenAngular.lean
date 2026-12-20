module

public import VacuumTransport.VacuumSequence.RosenDirections
public import VacuumTransport.Atlas.WeightedPushforward

/-!
# The complete two-direction limit

The time moment fixes the mass at each spatial point. Antipodal
symmetry divides it equally between the two directions. This
identifies the angular integral for every continuous test of compact
spatial support in the chart.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


open Atlas.Transition Gluing

def paired (F : Xs 4 → ℝ) (x : E) := F (x,pole) + F (x,opposite)

lemma paired_continuous {F : Xs 4 → ℝ} (hf : Continuous F) : Continuous (paired F) :=
  (hf.comp (continuous_id.prodMk continuous_const)).add
    (hf.comp (continuous_id.prodMk continuous_const))

lemma paired_support {F : Xs 4 → ℝ} {K : Set E} (hk : IsClosed K)
    (hc : ∀ z : Xs 4, z.1 ∉ K → F z = 0) : tsupport (paired F) ⊆ K := by
  apply closure_minimal _ hk
  intro x hx
  by_contra hn
  exact hx (by rw [paired,hc _ hn,hc _ hn,add_zero])

lemma time_component_sq : (normal 0) ^ 2 = 1 / 2 := by
  norm_num [normal_apply,n]

lemma integrand_pair (F : Xs 4 → ℝ) {z : Xs 4} (hz : z.2 = pole ∨ z.2 = opposite) :
    paired F z.1 * ((z.2 : E) 0) ^ 2 = doubled F z / 2 := by
  obtain ⟨x,w⟩ := z
  change w = pole ∨ w = opposite at hz
  rcases hz with rfl | rfl
  · have hr : reverseDirection (x,pole) = (x,opposite) := rfl
    rw [doubled,hr,paired]
    change _ * (normal 0) ^ 2 = _
    rw [time_component_sq]
    ring
  · have hr : reverseDirection (x,opposite) = (x,pole) :=
      reverseDirection_involutive (x,pole)
    rw [doubled,hr,paired]
    change _ * ((-normal) 0) ^ 2 = _
    rw [PiLp.neg_apply,neg_sq,time_component_sq]
    ring

variable {p : ℝ} {hp : 3 < p} {r : Selection} {μ : Measure (Xs 4)}

theorem angular_integral (h : (sequence hp).EinsteinVlasov r μ)
    {F : Xs 4 → ℝ} {K : Set E} (hK : IsCompact K) (hs : K ⊆ dom)
    (hf : Continuous F) (hc : ∀ z : Xs 4, z.1 ∉ K → F z = 0) :
    Integrable F μ ∧
    Integrable (fun x : Pt => 2 * paired F ((coord 4).symm x) * cos (phase x) ^ 2) ∧
    (∫ z, F z ∂μ) = ∫ x : Pt, 2 * paired F ((coord 4).symm x) * cos (phase x) ^ 2 := by
  have hi := associated_integrable h.associated hK hs hf hc
  have ht := paired_support hK.isClosed hc
  obtain ⟨hj,_,he⟩ := time_moment h (paired_continuous hf)
    (hK.of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans hs)
  refine ⟨hi,hj,?_⟩
  rw [he]
  have ha : (fun z : Xs 4 => paired F z.1 * (z.2 : E) 0 ^ 2) =ᵐ[μ]
      fun z => doubled F z / 2 :=
    (ae_direction h).mono fun _ hz => integrand_pair F hz.2
  rw [integral_congr_ae ha,integral_div,integral_doubled h.even hf hi]
  ring

end VacuumTransport.Microlocal.VacuumSequence.Rosen
