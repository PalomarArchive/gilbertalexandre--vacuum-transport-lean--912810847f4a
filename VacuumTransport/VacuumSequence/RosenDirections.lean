module

public import VacuumTransport.VacuumSequence.RosenBackreaction
public import VacuumTransport.Microlocal.PhysicalMeasureExt

/-!
# Support of the rotating-wave defect

Testing by the square of the phase covector forces every null
direction carrying mass to be collinear with it. We identify the
two normalized directions explicitly.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric Real Matrix
open scoped ContDiff Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence.Rosen


def normal : E := (coord 4).symm ((√2 : ℝ)⁻¹ • n)

lemma normal_apply (i : Ix) : normal i = (√2)⁻¹ * n i := rfl

lemma norm_four_sq (ξ : E) : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Fin.sum_univ_four, RCLike.inner_apply, conj_trivial, sq]

lemma normal_norm : ‖normal‖ = 1 := by
  have hn : ‖normal‖ ^ 2 = 1 := by
    rw [norm_four_sq]
    norm_num [normal_apply,n]
  nlinarith [norm_nonneg normal]

def pole : Sph 4 := ⟨normal,mem_sphere_zero_iff_norm.mpr normal_norm⟩

def opposite : Sph 4 :=
  ⟨-normal,mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans normal_norm)⟩

lemma qb_background (x ξ : E) :
    qb_g (background.metric x) (cv ξ) =
      -(ξ 0 ^ 2) + ξ 1 ^ 2 + (ξ 2 ^ 2 + ξ 3 ^ 2) / scale (phase (coord 4 x)) ^ 2 := by
  rw [qb_g,background_inv]
  norm_num [qbI,bdotI,block,Fin.sum_univ_four,cv]
  ring

theorem null_direction {x ξ : E} (hn : ‖ξ‖ = 1)
    (hq : qb_g (background.metric x) (cv ξ) = 0) (hs : ξ 0 + ξ 1 = 0) :
    ξ = normal ∨ ξ = -normal := by
  have h1 : ξ 1 = -ξ 0 := by linarith
  rw [qb_background,h1,neg_sq,neg_add_cancel,zero_add] at hq
  have hu : ξ 2 ^ 2 + ξ 3 ^ 2 = 0 := (div_eq_zero_iff.mp hq).resolve_right
    (pow_ne_zero _ (scale_ne _))
  have h2 : ξ 2 = 0 := by nlinarith [sq_nonneg (ξ 3)]
  have h3 : ξ 3 = 0 := by nlinarith [sq_nonneg (ξ 2)]
  have ht : ξ 0 ^ 2 = (√2 : ℝ)⁻¹ ^ 2 := by
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have h := norm_four_sq ξ
    rw [hn,h1,neg_sq,h2,h3] at h
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
  · left
    ext i
    fin_cases i <;> norm_num [normal_apply,n,h1,h2,h3,h]
  right
  ext i
  fin_cases i <;> norm_num [normal_apply,n,h1,h2,h3,h]

lemma compact_inside (U : Set E) (k : ℕ) : HasCompactSupport (insideApprox U k) := by
  refine (hasCompactSupport_openApprox U k).isCompact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ (isClosed_tsupport _))
  intro x hx
  exact subset_tsupport _ (fun he => hx (by simp [insideApprox,he]))

variable {p : ℝ} {hp : 3 < p} {r : Selection} {μ : Measure (Xs 4)}

theorem ae_direction (h : (sequence hp).EinsteinVlasov r μ) :
    ∀ᵐ z ∂μ, z.1 ∈ dom ∧ (z.2 = pole ∨ z.2 = opposite) := by
  have he (k : ℕ) : ∀ᵐ z ∂μ,
      insideApprox dom k z.1 * ((z.2 : E) 0 + (z.2 : E) 1) ^ 2 = 0 := by
    obtain ⟨hi,hh⟩ := null_moment h (continuous_insideApprox dom k) (compact_inside dom k)
      (insideApprox_support dom k)
    have hn : 0 ≤ (fun z : Xs 4 => insideApprox dom k z.1 *
        ((z.2 : E) 0 + (z.2 : E) 1) ^ 2) :=
      fun z => mul_nonneg (insideApprox_range dom k z.1).1 (sq_nonneg _)
    exact (integral_eq_zero_iff_of_nonneg hn hi).mp hh
  filter_upwards [h.null,ae_all_iff.mpr he] with z hz hh
  have ht := tendsto_insideApprox open_dom (show z.1 ∈ dom from hz.1)
  obtain ⟨k,hk⟩ := (ht.eventually (lt_mem_nhds (zero_lt_one' ℝ))).exists
  have hk' : 0 < insideApprox dom k z.1 := hk
  have hs := (mul_eq_zero.mp (hh k)).resolve_left hk'.ne'
  have hu := null_direction (x := z.1) (ξ := z.2) (mem_sphere_zero_iff_norm.mp z.2.property)
    hz.2 (sq_eq_zero_iff.mp hs)
  exact ⟨hz.1,hu.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)⟩

end VacuumTransport.Microlocal.VacuumSequence.Rosen
