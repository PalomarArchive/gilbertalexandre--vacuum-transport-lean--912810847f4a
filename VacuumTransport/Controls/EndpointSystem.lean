module

public import VacuumTransport.Controls.EndpointSequence
public import VacuumTransport.VacuumSequence.Flux

/-!
# The full mixed system on a compactly perturbed Minkowski background

For a compact metric perturbation both the linearized field and the exact
coefficient increment are Schwartz. Their divergence is the physical
Einstein force. The calculation uses no artificial forcing term.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Endpoint

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

open Microlocal Microlocal.VacuumSequence
open scoped Matrix

open Finset Mixed
local notation "J" => (Fin m × FI m)

def originTile (m : ℕ) : Tile m where
  radius := 1
  pos := zero_lt_one
  small := le_rfl
  size := 0
  index := fun _ => 0
  mem := by
    rw [latBox,Fintype.mem_piFinset]
    exact fun _ => mem_range.mpr (by omega)

lemma origin_phys (x : E) : (originTile m).phys x = x := by
  have h : (originTile m).center = 0 := by
    ext i
    simp [Tile.center,cellCenter,originTile]
  rw [Tile.phys,h,zero_add]
  exact one_smul ℝ x

lemma outside {x : E} (hx : x ∉ box m 2) : 2 < ‖x‖ := by
  contrapose! hx
  intro i
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x i).trans hx

variable [NeZero m] {S : Family m}

structure CompactFlat (S : Family m) : Prop where
  flat : S.g = fun _ => minkowskiMetric
  off : ∀ k x, 2 < ‖x‖ → S.G k x = minkowskiMetric

lemma metric_off {ε : ℝ} (hs : Small (displacement m ε)) (a : Fin m)
    {x : E} (hx : 2 < ‖x‖) : metric a (displacement m ε) hs x = minkowskiMetric := by
  apply LorentzMetric.ext_frame
  rw [metric_frame,minkowskiMetric_frame]
  ext i j
  simp only [frame,Matrix.of_apply,shift_deriv,displacement_grad_zero ε hx,
    zero_apply,zero_smul,add_zero,ev_apply,axis,Matrix.one_apply]

lemma Bounds.compactFlat {B : ℝ} {a : Fin m} (h : Bounds m B) (ha : a ≠ 0) (hm : 4 ≤ m) :
    CompactFlat (h.family ha hm) := ⟨rfl,fun k _ hx => metric_off (h.scaled_small k) _ hx⟩

namespace CompactFlat

variable (H : CompactFlat S)

include H in
lemma metric_delta (k : ℕ) (x : E) :
    S.H k (coord m x) = (S.G k x).mat - bmat := by
  rw [Family.H,H.flat]
  simp only [Pi.sub_apply,chart_pull,minkowskiMetric_mat]

include H in
lemma H_zero (k : ℕ) (x : E) (hx : 2 < ‖x‖) : S.H k (coord m x) = 0 := by
  rw [H.metric_delta,H.off k x hx,minkowskiMetric_mat,sub_self]

def field (H : CompactFlat S) (k : ℕ) (P : FI m) : Cut m where
  fn x := S.H k (coord m x) P.1 P.2
  smooth := (S.regH k).pull _ _
  compact := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 2) fun x hx => ?_
    rw [H.H_zero k x (by simpa using hx)]
    rfl

def wave (k : ℕ) (P : FI m) := (H.field k P).sch

lemma wave_apply (k : ℕ) (P : FI m) (x : E) :
    H.wave k P x = (((S.G k x).mat P.1 P.2 - bmat P.1 P.2 : ℝ) : ℂ) := by
  simp only [wave,Cut.sch_apply,field,H.metric_delta,Matrix.sub_apply]

lemma wave_zero (k : ℕ) (P : FI m) {x : E} (hx : x ∉ box m 2) :
    H.wave k P x = 0 := by
  rw [H.wave_apply,H.off _ _ (outside hx),minkowskiMetric_mat,sub_self,Complex.ofReal_zero]

lemma slope (k : ℕ) (P : FI m) (a : Fin m) (x : E) :
    dj a (H.wave k P) x = (S.U k x a P.1 P.2 : ℂ) := by
  change dS (H.field k P).sch a x = _
  rw [Cut.dS_apply]
  have he : (H.field k P).fn =
      fun y => chart (S.G k) (coord m y) P.1 P.2 - bmat P.1 P.2 := by
    funext y
    simp only [field,H.metric_delta,chart_pull,Matrix.sub_apply]
  rw [he,D_sub ((S.regG k).pull _ _) contDiff_const,D_coord ((S.regG k) P.1 P.2)]
  simp only [D,fderiv_const_apply,zero_apply,sub_zero]
  rfl

def increment (H : CompactFlat S) (k : ℕ) (i j : J) : Cut m where
  fn := (originTile m).delta S k minkowskiMetric i j
  smooth := (originTile m).delta_smooth S k _ _ _
  compact := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 2) fun x hx => ?_
    rw [Tile.delta,origin_phys,H.off k x (by simpa using hx),sub_self]

def perturbation (k : ℕ) (i j : J) := (H.increment k i j).sch

lemma perturbation_apply (k : ℕ) (i j : J) (x : E) :
    H.perturbation k i j x = ((symCoefB (S.G k x) i.1 j.1 i.2 j.2 -
      symCoefB minkowskiMetric i.1 j.1 i.2 j.2 : ℝ) : ℂ) := by
  simp only [perturbation,Cut.sch_apply,increment,Tile.delta,origin_phys]

lemma perturbation_zero (k : ℕ) (i j : J) {x : E} (hx : x ∉ box m 2) :
    H.perturbation k i j x = 0 := by
  rw [H.perturbation_apply,H.off _ _ (outside hx),sub_self,Complex.ofReal_zero]

lemma symmetric (k : ℕ) (i j : J) : H.perturbation k i j = H.perturbation k j i := by
  have he (g : LorentzMetric m) :
      symCoefB g i.1 j.1 i.2 j.2 = symCoefB g j.1 i.1 j.2 i.2 :=
    BformI_symm _ _ _ g.inv_symM _ _
  ext1 x
  simp only [H.perturbation_apply,he]

def window (m : ℕ) : Cut m :=
  let χ : ContDiffBump (0:Rm m) := ⟨2,3,by norm_num,by norm_num⟩
  ⟨fun x => χ x,χ.contDiff,χ.hasCompactSupport⟩

omit [NeZero m] in
lemma window_one {x : E} (hx : ‖x‖ ≤ 2) : window m x = 1 := by
  let χ : ContDiffBump (0:E) := ⟨2,3,by norm_num,by norm_num⟩
  exact χ.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact hx)

include H in
lemma U_zero (k : ℕ) (x : E) (hx : 2 < ‖x‖) (a : Fin m) (P : FI m) :
    S.U k x a P.1 P.2 = 0 := by
  have ht : tsupport (H.field k P).fn ⊆ closedBall 0 2 := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    by_contra h
    exact hy (by change S.H k (coord m y) P.1 P.2 = 0
                 rw [H.H_zero k y (by simpa using h)]
                 rfl)
  have hn : x ∉ tsupport (H.field k P).fn := fun h => hx.not_ge (by simpa using ht h)
  apply Complex.ofReal_injective
  rw [← H.slope k P a x]
  change dS (H.field k P).sch a x = _
  rw [Cut.dS_apply,Cut.D_zero hn]

include H in
lemma flux_full (k : ℕ) (a : Fin m) (P : FI m) (x : E) :
    S.full (window m) P k a x = ∑ j : J,
      symCoefB (S.G k x) a j.1 P j.2 * S.U k x j.1 j.2.1 j.2.2 := by
  rw [Family.full_apply,H.flat,flux_components,flux_components]
  simp only [show chart (fun _ : E => (minkowskiMetric : LorentzMetric m)) = fun _ => bmat
      from rfl,dgF_const,Pi.zero_apply,Matrix.zero_apply,mul_zero,sum_const_zero,sub_zero]
  conv_rhs => rw [Fintype.sum_prod_type,sum_comm]
  by_cases hx : ‖x‖ ≤ 2
  · rw [window_one hx,one_mul]
  change window m x * (∑ Q : FI m, ∑ b, symCoefB (S.G k x) a b P Q *
    S.U k x b Q.1 Q.2) = _
  simp only [H.U_zero k x (not_le.mp hx),mul_zero,sum_const_zero]

lemma flux_eq (k : ℕ) (a : Fin m) (P : FI m) :
    ∑ j, Mixed.flux (Principal.frozen minkowskiMetric)
      (H.perturbation k) (H.wave k) (a,P) j = (S.full (window m) P k a).sch := by
  ext1 x
  rw [sum_apply,Cut.sch_apply,H.flux_full,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Mixed.flux,Mixed.slope,Principal.frozen,add_apply,smul_apply,smul_eq_mul,
    smul2_apply,H.perturbation_apply,H.slope,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem forcing_eq (k : ℕ) (P : FI m) :
    Mixed.forcing (Principal.frozen minkowskiMetric)
      (H.perturbation k) (H.wave k) P = (S.force (window m) P k).sch := by
  ext1 x
  simp only [Mixed.forcing,H.flux_eq,sum_apply,Cut.sch_apply,Family.force,
    Cut.total,Cut.diff,Complex.ofReal_sum]
  exact sum_congr rfl fun a _ => Cut.dS_apply _ _ _

end CompactFlat

end VacuumTransport.Endpoint
