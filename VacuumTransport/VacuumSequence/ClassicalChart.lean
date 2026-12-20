module

public import VacuumTransport.Microlocal.ClassicalMatrix
public import VacuumTransport.VacuumSequence.ChartDefect

/-!
# Classical pseudodifferential tests on the selected metric differences

The patch on a chart uses the same matrix density, selection and compact
cutoff as the physical stress. Pulling the tested forms to an arbitrary
common diagonal refinement preserves the order-zero and order-two limits.
On the interior the resulting trace is independent of the extension.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace VacuumTransport.Microlocal

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap ComplexConjugate

variable {m : ℕ}

local notation "E" => Rm m


namespace VacuumSequence.Patch

open scoped Matrix

variable [NeZero m] {p : ℝ} {S : OpenChart m p} (W : Patch S)
  {a b r : Selection}

/-- Entrywise pairing against a matrix-valued continuous principal symbol. -/
def localTrace (a : Selection) (s : FI m → FI m → SpatialSymbol m) (z : Xs m) : ℂ :=
  (Matrix.of (fun P Q => (s P Q).val z.1 z.2) * (W.data a).MD.density z).trace

lemma trace_expansion (a : Selection) (s : FI m → FI m → SpatialSymbol m) :
    W.localTrace a s = fun z => ∑ P, ∑ Q, (s P Q).val z.1 z.2 * (W.data a).MD.D z P Q := by
  funext z
  exact (W.data a).MD.trace_eq (fun P Q z => (s P Q).val z.1 z.2) z

lemma trace_entry_integrable (a : Selection) (s : SpatialSymbol m) (P Q : FI m) :
    Integrable (fun z => s.val z.1 z.2 * (W.data a).MD.D z P Q) (W.data a).MD.τ :=
  CrossDefect.integrable_weight (continuous_sph_eval s.cont)
    (fun z => (s.space z.2).norm_le _) ((W.data a).MD.integrable P Q)

lemma trace_integrable (a : Selection) (s : FI m → FI m → SpatialSymbol m) :
    Integrable (W.localTrace a s) (W.data a).MD.τ := by
  rw [W.trace_expansion]
  refine integrable_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ => ?_
  exact W.trace_entry_integrable a (s P Q) P Q

/-- Normalized, compactly supported metric differences on the selected
subsequence. The compact support refers to the input of Λ. -/
def field (r : Selection) (P : FI m) (k : ℕ) : L2 m :=
  lam (W.perturbation r P k).sch

lemma field_weak (r : Selection) (P : FI m) : WeaklyNull (W.field r P) :=
  ((W.full.toSym W.χ).weaklyNull_w P).comp r.mono

lemma perturbation_small (r : Selection) (P : FI m) :
    Tendsto (fun k => ‖((W.perturbation r P k).sch.toLp 2 : L2 m)‖) atTop (𝓝 0) :=
  ((W.full.toSym W.χ).h_L2 P).comp r.mono.tendsto_atTop

/-- Refinement requires no second extraction. This density is indexed
by the identity subsequence of the common selection. -/
def classicalDefect (hr : r.Refines (W.selected a)) : MatrixDefect (W.field r) where
  φ := id
  mono := strictMono_id
  τ := (W.data a).MD.τ
  finite := (W.data a).MD.finite
  D := (W.data a).MD.D
  meas := (W.data a).MD.meas
  integrable := (W.data a).MD.integrable
  psd := (W.data a).MD.psd
  lim P Q ψ σ hψ hc hσ := by
    obtain ⟨f,hf,he⟩ := hr
    apply (((W.data a).MD.lim P Q ψ σ hψ hc hσ).comp hf).congr'
    filter_upwards [he] with k hk
    simp only [Function.comp_apply,field,id_eq,perturbation,← hk]
    rfl

theorem classical (hr : r.Refines (W.selected a))
    {q s : FI m → FI m → SpatialSymbol m} (h : ∀ P Q, (q P Q).PrincipalPart (s P Q)) :
    Tendsto (fun k => ∑ P, inner ℂ (lam (W.perturbation r P k).sch)
      (∑ Q, (q P Q).op (lam (W.perturbation r Q k).sch)))
      atTop (𝓝 (∫ z, W.localTrace a s z ∂(W.data a).MD.τ)) := by
  exact ((W.classicalDefect hr).classical_matrix (W.field_weak r) h).2


theorem principal_order_two (hr : r.Refines (W.selected a))
    {q : FI m → FI m → OrderTwoSymbol m} {s : FI m → FI m → SpatialSymbol m}
    (h : ∀ P Q, (q P Q).normalized.PrincipalPart (s P Q)) :
    Tendsto (fun k => ∑ P, ∑ Q, (q P Q).form (W.perturbation r P k).sch
      (W.perturbation r Q k).sch) atTop (𝓝 (∫ z, W.localTrace a s z ∂(W.data a).MD.τ)) := by
  exact ((W.classicalDefect hr).order_two_matrix (W.field_weak r)
    (f := fun P k => (W.perturbation r P k).sch)
    (W.perturbation_small r) (fun _ _ => FTL_lam _) h).2


lemma trace_integral (a : Selection) (s : FI m → FI m → SpatialSymbol m) :
    (∫ z, W.localTrace a s z ∂(W.data a).MD.τ) =
      ∑ P, ∑ Q, ∫ z, (s P Q).val z.1 z.2 * (W.data a).MD.D z P Q ∂(W.data a).MD.τ := by
  rw [W.trace_expansion]
  have h (P Q : FI m) := W.trace_entry_integrable a (s P Q) P Q
  rw [integral_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ => h P Q]
  exact Finset.sum_congr rfl fun P _ => integral_finsetSum _ fun Q _ => h P Q

/-- Changing the chart cutoff outside the overlap leaves every trace
whose principal profile is supported in that overlap unchanged. -/
theorem trace_agree (V : Patch S) (ha : r.Refines (W.selected a))
    (hb : r.Refines (V.selected b)) {K : Set E} (hK : IsCompact K)
    (hKV : K ⊆ W.U ∩ V.U) {s : FI m → FI m → SpatialSymbol m}
    (hs : ∀ P Q x, x ∉ K → ∀ ζ, (s P Q).val x ζ = 0) :
    (∫ z, W.localTrace a s z ∂(W.data a).MD.τ) =
      ∫ z, V.localTrace b s z ∂(V.data b).MD.τ := by
  rw [W.trace_integral,V.trace_integral]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  exact joint_of_product_tests ((W.data a).MD.integrable P Q) ((V.data b).MD.integrable P Q)
    (W.overlap V ha hb P Q) (s P Q).cont hK (hs P Q) hKV

end VacuumSequence.Patch

end VacuumTransport.Microlocal
