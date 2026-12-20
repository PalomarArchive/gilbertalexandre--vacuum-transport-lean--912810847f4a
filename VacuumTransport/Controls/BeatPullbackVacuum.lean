module

public import VacuumTransport.Controls.BeatPullbackGeometry
public import VacuumTransport.Controls.BeatPullbackMixed
public import VacuumTransport.Controls.EndpointPhysical
public import VacuumTransport.VacuumSequence.TheoremOne

/-!
# The beat as a vacuum sequence with vanishing physical defect

Dropping the finitely many low frequencies retains the frozen
estimates. The very same shifted waves are now the components of
a flat pullback sequence with uniform first-derivative bounds. Every
physical measure of this sequence vanishes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Beats.Exchange

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap
open Microlocal Microlocal.VacuumSequence

local notation "E" => Rm 4


open Principal Mixed

variable {χ : Cut 4} {t p : ℝ}

namespace Tail

variable (T : Tail χ t)

lemma large : Tendsto (fun j => T.start + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j T.start) tendsto_id

lemma derivative_eq (j : ℕ) (x : E) (a i k : Fin 4) :
    dgF (chart (T.pullback j)) (coord 4 x) a i k =
      D a (difference (displacement χ t (T.start+j)) (i,k)) x := by
  let u := difference (displacement χ t (T.start+j)) (i,k)
  have he : (fun y => chart (T.pullback j) y i k) =
      (fun y => bmat i k + u ((coord 4).symm y)) := by
    funext y
    have h := T.delta (i,k) j ((coord 4).symm y)
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  change pdv a (fun y => chart (T.pullback j) y i k) (coord 4 x) = _
  rw [he,D_coord_symm (contDiff_const.add u.smooth),D_add contDiff_const u.smooth]
  simp [u,D]

theorem derivative_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, arrAbs (dgF (chart (T.pullback j)) (coord 4 x)) ≤ M := by
  choose M hM hb using fun a i k : Fin 4 => ((jet_difference χ t (i,k) 1).diff a).uniform.bound
  refine ⟨∑ a, ∑ i, ∑ k, M a i k,Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hM _ _ _,fun j x => ?_⟩
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun k _ => ?_
  rw [T.derivative_eq]
  exact hb _ _ _ _ _

theorem uniform (i k : Fin 4) :
    TendstoUniformly (fun j x => (T.pullback j x).mat i k) (fun _ => bmat i k) atTop := by
  obtain ⟨M,_,hm⟩ := (jet_difference χ t (i,k) 0).uniform.decay
  have ht := (N_large.inv_tendsto_atTop.const_mul M).comp T.large
  rw [mul_zero] at ht
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj x
  rw [dist_comm,Real.dist_eq,T.delta (i,k)]
  exact (hm _ _).trans_lt hj

variable (hp : 3 < p)

lemma gradient (K : Set E) (hK : IsCompact K) (hp : 3 < p) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ j,
      (∫⁻ x in K, ENNReal.ofReal (arrAbs (dgF (chart (T.pullback j)) (coord 4 x))) ^ p) ≤ L := by
  obtain ⟨M,_,hM⟩ := T.derivative_bound
  have h : 0 ≤ p := by linarith
  refine ⟨ENNReal.ofReal M ^ p * volume K, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg h ENNReal.ofReal_ne_top) hK.measure_lt_top.ne, fun j => ?_⟩
  rw [← setLIntegral_const]
  exact lintegral_mono fun x => ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hM j x)) h

def sequence (hp : 3 < p) : OpenChart 4 p where
  dom := univ
  isOpen_dom := isOpen_univ
  dim := le_rfl
  g _ := minkowskiMetric
  G := T.pullback
  reg _ _ := contDiffOn_const
  regG j i k := (Endpoint.metric_smooth (by decide : (2:Fin 4) ≠ 0) (T.small j) i k).contDiffOn
  vacuum j x _ := T.vacuum j (coord 4 x)
  local_uniform i k _ _ _ := (T.uniform i k).tendstoUniformlyOn
  gradient K hK _ := T.gradient K hK hp

theorem no_defect {μ : Measure (Xs 4)} {r : Selection}
    (hμ : (T.sequence hp).Physical r μ) : μ = 0 :=
  Endpoint.physical_zero rfl rfl hμ

theorem transport : ∃ r : Selection, (T.sequence hp).EinsteinVlasov r 0 := by
  obtain ⟨r,μ,hμ⟩ := (T.sequence hp).vacuum_transport hp
  exact ⟨r,T.no_defect hp hμ.toPhysical ▸ hμ⟩

/-- The mixed system for the true metric differences, without an extra cutoff. -/
def mixed_tail (b : LorentzMetric 4) (hp : 0 < p) :
    M9Sequence p (frozen b) 0 (fun j => wave χ t (T.start+j)) :=
  let H := mixed χ t b hp
  ⟨H.S,H.finite,fun j => H.supported (T.start+j),H.M,H.bound,
    fun j => H.U (T.start+j),fun j => H.coeff_finite (T.start+j),H.coeff_small.comp T.large,
    fun j => H.V (T.start+j),fun j => H.wave_sup (T.start+j),H.wave_small.comp T.large,
    fun j => H.system (T.start+j)⟩

theorem matches_metric (j : ℕ) (P : FI 4) (x : E) :
    wave χ t (T.start+j) P x =
      ((((T.sequence hp).G j x).mat P.1 P.2 - ((T.sequence hp).g x).mat P.1 P.2 : ℝ) : ℂ) :=
  T.wave_eq P j x

end Tail

end VacuumTransport.Beats.Exchange
