module

public import VacuumTransport.Atlas.GlobalSupport
public import VacuumTransport.Atlas.HamiltonianCovariance

/-!
# Global stress observables

A continuous symmetric covariant tensor with compact spatial
support gives the degree-two observable obtained by raising both
covectors using the actual limit metric.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ComplexConjugate Matrix SchwartzMap

noncomputable section

namespace VacuumTransport.Atlas

open VacuumTransport.Microlocal VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}

namespace Cover

variable {M : Type*} [TopologicalSpace M] (A : Cover M m)


open Transition

local notation "E" => Rm m

abbrev Tensor (m : ℕ) := ℕ → Rm m → Mat m

def TensorSupported (v : Tensor m) (K : Set M) : Prop :=
  ∀ i, ∀ x ∈ (A.e i).target, (A.e i).symm x ∉ K → v i x = 0

structure TestTensor (v : Tensor m) : Prop where
  continuous : ∀ i, ContinuousOn (v i) (A.e i).target
  symmetric : ∀ i, ∀ x ∈ (A.e i).target, IsSymmM (v i x)
  overlap : ∀ i j, ∀ x ∈ (A.change i j).e.target,
    v j ((A.change i j).e.symm x) =
      ((A.change i j).J ((A.change i j).e.symm x))ᵀ * v i x *
        (A.change i j).J ((A.change i j).e.symm x)
  compact : ∃ K, IsCompact K ∧ A.TensorSupported v K

variable [NeZero m] {p : ℝ} {X : ℕ → OpenChart m p} {A} {v : Tensor m}

def stress (X : ℕ → OpenChart m p) (v : Tensor m) : Formula m :=
  fun i x ξ => -dqMetric_g ((X i).g x) (v i x) (cv ξ)

lemma inv_entry_smooth {g : E → LorentzMetric m} {x : E} (hg : SmoothMetricAt g x)
    (k l : Fin m) : ContDiffAt ℝ ∞ (fun y => (g y).inv k l) x := by
  let f := fun y => toArr (g y).mat - toArr (g x).mat
  have hf : ContDiffAt ℝ ∞ f x :=
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hg i j).sub contDiffAt_const
  have hd := contDiffAt_inv_entry (g x).det_mat_neg.ne (n := ∞) k l
  rw [← show f x = 0 from sub_self _] at hd
  have he (y : E) : (g x).mat + Matrix.of (f y) = (g y).mat := by
    change (g x).mat + ((g y).mat - (g x).mat) = _
    abel
  simpa only [Function.comp_def, he, mat_inv_eq] using hd.comp x hf

lemma Fixed.stress_continuous (h : A.Fixed X) (hv : A.TestTensor v) (i : ℕ) :
    ContinuousOn (Function.uncurry (stress X v i)) ((A.e i).target ×ˢ ({0} : Set E)ᶜ) := by
  intro z hz
  have hx : z.1 ∈ (A.e i).target := hz.1
  have hg := smoothMetricAt_chart (X i) ((h.domains i).subset hx)
  have hi (k l : Fin m) : ContinuousAt (fun y : E × E => ((X i).g y.1).inv k l) z :=
    (inv_entry_smooth hg k l).continuousAt.comp continuousAt_fst
  have ht := (hv.continuous i).continuousAt ((A.e i).open_target.mem_nhds hx)
  have ht' (k l : Fin m) : ContinuousAt (fun y : E × E => v i y.1 k l) z :=
    ((continuous_id (X := Mat m)).matrix_elem k l).continuousAt.comp (ht.comp continuousAt_fst)
  have hc (k : Fin m) : ContinuousAt (fun y : E × E => cv y.2 k) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.comp continuousAt_snd
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun y : E × E => stress X v i y.1 y.2) z
  unfold stress dqMetric_g bdot_g bdotI contr_g contrI
  simp only [neg_neg]
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun c _ => ?_
  refine ((hi a c).tendsto.mul ?_).mul (hc c).tendsto
  refine tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun d _ => ?_
  exact ((hi b d).tendsto.mul (hc b).tendsto).mul (ht' d a).tendsto

lemma Fixed.stress_overlap (h : A.Fixed X) (hv : A.TestTensor v) (i j : ℕ)
    (x : E) (hx : x ∈ (A.change i j).e.target) (ξ : E) :
    stress X v i x ξ =
      stress X v j ((A.change i j).e.symm x) ((A.change i j).fiber x ξ) := by
  let T := A.change i j
  let y := T.e.symm x
  have hy : y ∈ T.e.source := T.e.map_target hx
  have he : ((X j).g y).mat = (((X i).g x).pullback (T.J y) (T.det_ne hy)).mat := by
    rw [(h.compatible Selection.start i j).metric hy, LorentzMetric.pullback_mat]
    rw [show (A.change i j).e y = x from T.e.right_inv hx]
  change -dqMetric_g ((X i).g x) (v i x) (cv ξ) =
    -dqMetric_g ((X j).g y) (v j y) ((T.J y)ᵀ *ᵥ cv ξ)
  have hv' : v j y = (T.J y)ᵀ * v i x * T.J y := hv.overlap i j x hx
  rw [hv']
  have hc := contr_g_pullback ((X i).g x) (T.det_ne hy) (v i x) (cv ξ)
  have hb := bdot_g_pullback ((X i).g x) (T.det_ne hy)
    (contr_g ((X i).g x) (v i x) (cv ξ)) (cv ξ)
  rw [← hc] at hb
  unfold dqMetric_g bdot_g contr_g
  rw [inv_of_mat he]
  exact congrArg (fun c : ℝ => - -c) hb.symm

lemma TensorSupported.stress {K : Set M} (hk : A.TensorSupported v K)
    (X : ℕ → OpenChart m p) : A.Supported (Cover.stress X v) K := by
  intro i x hx hu ξ _
  simp [Cover.stress,hk i _ hx hu,dqMetric_g,bdot_g,contr_g]

theorem Fixed.observable_stress (h : A.Fixed X) (hv : A.TestTensor v) :
    A.Observable (stress X v) := by
  refine ⟨h.stress_continuous hv,?_,fun i j x hx ξ _ => h.stress_overlap hv i j x hx ξ,?_⟩
  · intro i x _ ξ _ t _
    simp only [stress,show cv (t • ξ) = t • cv ξ by rfl,dqMetric_g,bdot_g,contr_g,
      contrI_smul_right,bdotI_smul_left,bdotI_smul_right]
    ring
  obtain ⟨K,hK,hc⟩ := hv.compact
  exact ⟨K,hK,hc.stress X⟩

def Fixed.stressTest (h : A.Fixed X) (hv : A.TestTensor v) : A.tests :=
  ⟨stress X v,h.observable_stress hv⟩

end Cover

end VacuumTransport.Atlas
