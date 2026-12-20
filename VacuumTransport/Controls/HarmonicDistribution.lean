module

public import VacuumTransport.Counterexamples
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The order-four distribution in the third control

The stencil is a polarization identity for ∂₁⁴ − 6∂₁²∂₂² + ∂₂⁴.
It acts on smooth germs, including complex-valued tests. Its order
bound and radial annihilation hold for arbitrary C⁴ germs.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace VacuumTransport.Control3

abbrev Plane := ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rayJet (k : ℕ) (f : Plane → E) (v : Plane) :=
  iteratedFDeriv ℝ k f 0 (fun _ => v)

def axial : Plane := (1,0)
def lateral : Plane := (0,1)

def harmonic (f : Plane → E) :=
  (2:ℝ) • (rayJet 4 f axial + rayJet 4 f lateral) -
    (1/2:ℝ) • (rayJet 4 f (axial + lateral) + rayJet 4 f (axial - lateral))

def rho (v : Plane) := v.1^2 + v.2^2

def anisotropy (v : Plane) := v.1^2 - v.2^2

variable {f g : Plane → E}

lemma rayJet_line {k : ℕ} (hf : ContDiffAt ℝ k f 0) (v : Plane) :
    rayJet k f v = iteratedDeriv k (fun r : ℝ => f (r • v)) 0 := by
  let L : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  obtain ⟨s,hs,ho,hz⟩ := mem_nhds_iff.mp (hf.eventually (by simp))
  have hc : ContDiffOn ℝ k f s := fun _ hx => (hs hx).contDiffWithinAt
  have ht := ho.preimage L.continuous
  have hy : L 0 ∈ s := by rw [map_zero]; exact hz
  have h := L.iteratedFDerivWithin_comp_right hc ho.uniqueDiffOn ht.uniqueDiffOn hy
    (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k ht hy,
    iteratedFDerivWithin_of_isOpen k ho hy,map_zero] at h
  change _ = iteratedDeriv k (f ∘ L) 0
  rw [iteratedDeriv_eq_iteratedFDeriv,h,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [L,rayJet]

lemma harmonic_congr (h : f =ᶠ[𝓝 0] g) : harmonic f = harmonic g := by
  simp only [harmonic,rayJet,(h.iteratedFDeriv ℝ 4).eq_of_nhds]

lemma harmonic_add (hf : ContDiffAt ℝ 4 f 0) (hg : ContDiffAt ℝ 4 g 0) :
    harmonic (f+g) = harmonic f + harmonic g := by
  simp only [harmonic,rayJet,iteratedFDeriv_add_apply hf hg,
    add_apply,smul_add]
  abel

lemma harmonic_smul {R : Type*} [Monoid R] [DistribMulAction R E] [SMulCommClass ℝ R E]
    [ContinuousConstSMul R E] (a : R) (hf : ContDiffAt ℝ 4 f 0) :
    harmonic (a • f) = a • harmonic f := by
  simp only [harmonic,rayJet,iteratedFDeriv_const_smul_apply hf,
    smul_apply,smul_add,smul_sub]
  rw [smul_comm (2:ℝ) a,smul_comm (2:ℝ) a,smul_comm (1/2:ℝ) a,smul_comm (1/2:ℝ) a]

lemma radial_line {g : ℝ → E} (hg : ContDiffAt ℝ 4 g 0) :
    iteratedDeriv 4 (fun r : ℝ => r^2 • g r) 0 =
      (12:ℝ) • iteratedDeriv 2 g 0 := by
  have hf : ContDiffAt ℝ (4 : ℕ) (fun r : ℝ => r^2) 0 := by fun_prop
  have h := iteratedDerivWithin_smul (n := 4) (Set.mem_univ _) uniqueDiffOn_univ
    hf.contDiffWithinAt hg.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at h
  erw [h]
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_pow_zero,Nat.choose,Nat.factorial]
  module

lemma rayJet_radial (hf : ContDiffAt ℝ 4 f 0) (v : Plane) :
    rayJet 4 (fun z => rho z • f z) v = (12 * rho v) • rayJet 2 f v := by
  have hr : ContDiff ℝ 4 rho := by unfold rho; fun_prop
  have h : ContDiffAt ℝ 4 (fun r : ℝ => f (r • v)) 0 :=
    ContDiffAt.comp (f := fun r : ℝ => r • v) 0 (by simpa using hf)
      (contDiffAt_id.smul contDiffAt_const)
  have he (r : ℝ) : rho (r • v) = r^2 * rho v := by
    simp only [rho, Prod.smul_fst, Prod.smul_snd,smul_eq_mul]; ring
  have hc : ContDiffAt ℝ 4 (fun z => rho z • f z) 0 := hr.contDiffAt.smul hf
  rw [rayJet_line hc,rayJet_line (hf.of_le (by norm_num : (↑(2:ℕ) : WithTop ℕ∞) ≤ 4))]
  simp_rw [he,mul_smul]
  have hc' : ContDiffAt ℝ 4 (fun t : ℝ => rho v • f (t • v)) 0 := contDiffAt_const.smul h
  rw [radial_line hc',iteratedDeriv_fun_const_smul_field]

lemma quadratic_add_sub (f : Plane → E) (v w : Plane) :
    rayJet 2 f (v+w) + rayJet 2 f (v-w) =
      (2:ℝ) • (rayJet 2 f v + rayJet 2 f w) := by
  let B := (iteratedFDeriv ℝ 2 f 0).curryLeft
  have he (z : Plane) : rayJet 2 f z = ((B z).curryLeft z) ![] := by
    rw [ContinuousMultilinearMap.curryLeft_apply]
    dsimp only [B]
    rw [ContinuousMultilinearMap.curryLeft_apply,rayJet]
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [he,map_add,map_sub,add_apply,sub_apply,two_smul]
  simp only [ContinuousMultilinearMap.curryLeft_apply,add_apply,sub_apply]
  abel

theorem harmonic_radial (hf : ContDiffAt ℝ 4 f 0) :
    harmonic (fun z => rho z • f z) = 0 := by
  simp only [harmonic,rayJet_radial hf]
  have h : rho axial = 1 := by norm_num [rho,axial]
  have k : rho lateral = 1 := by norm_num [rho,lateral]
  have a : rho (axial+lateral) = 2 := by norm_num [rho,axial,lateral]
  have b : rho (axial-lateral) = 2 := by norm_num [rho,axial,lateral]
  rw [h,k,a,b,← smul_add,← smul_add,quadratic_add_sub]
  module

lemma rayJet_bound (v : Plane) (hv : ‖v‖ ≤ 1) :
    ‖rayJet 4 f v‖ ≤ ‖iteratedFDeriv ℝ 4 f 0‖ := by
  refine ((iteratedFDeriv ℝ 4 f 0).le_opNorm (fun _ => v)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)

theorem harmonic_bound (f : Plane → E) :
    ‖harmonic f‖ ≤ 5 * ‖iteratedFDeriv ℝ 4 f 0‖ := by
  have h₁ := rayJet_bound (f := f) axial (by norm_num [axial,Prod.norm_def])
  have h₂ := rayJet_bound (f := f) lateral (by norm_num [lateral,Prod.norm_def])
  have h₃ := rayJet_bound (f := f) (axial+lateral) (by norm_num [axial,lateral,Prod.norm_def])
  have h₄ := rayJet_bound (f := f) (axial-lateral) (by norm_num [axial,lateral,Prod.norm_def])
  unfold harmonic
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  norm_num
  linarith [norm_add_le (rayJet 4 f axial) (rayJet 4 f lateral),
    norm_add_le (rayJet 4 f (axial+lateral)) (rayJet 4 f (axial-lateral))]

lemma rayJet_anisotropy (v : Plane) (c : E) :
    rayJet 4 (fun z => (anisotropy z)^2 • c) v =
      (24 * (anisotropy v)^2) • c := by
  have hf : ContDiffAt ℝ 4 (fun z => (anisotropy z)^2 • c) 0 := by
    unfold anisotropy
    fun_prop
  rw [rayJet_line hf]
  have he (r : ℝ) : (anisotropy (r • v))^2 = r^4 * (anisotropy v)^2 := by
    simp only [anisotropy,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have h : ContDiffAt ℝ (4:ℕ) (fun r : ℝ => r^4) 0 := by fun_prop
  simp_rw [he,mul_smul]
  rw [iteratedDeriv_smul_const h]
  norm_num [iteratedDeriv_fun_pow_zero,Nat.factorial]

theorem harmonic_anisotropy (c : E) :
    harmonic (fun z => (anisotropy z)^2 • c) = (96:ℝ) • c := by
  simp only [harmonic,rayJet_anisotropy]
  norm_num [anisotropy,axial,lateral]
  module

end VacuumTransport.Control3

end
