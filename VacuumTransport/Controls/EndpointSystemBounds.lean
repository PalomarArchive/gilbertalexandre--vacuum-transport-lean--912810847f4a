module

public import VacuumTransport.Controls.EndpointSystem

/-!
# Bounds for the compactly perturbed divergence system

Compact convergence supplies the small coefficients. The cubic gradient
energy controls the wave, the coefficient derivatives and the genuine
quadratic force, at the critical exponent.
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

variable [NeZero m] {S : Family m}

namespace CompactFlat

lemma uniform_small {ι : Type} [Fintype ι] {u : ℕ → ι → 𝓢(E,ℂ)}
    (hs : ∀ i, S.Small (box m 2) 0 (fun k x => ‖u k i x‖))
    (hz : ∀ k i, ∀ x ∉ box m 2, u k i x = 0) :
    ∃ V : ℕ → ℝ≥0∞, Tendsto V atTop (𝓝 0) ∧ (∀ k, V k ≠ ⊤) ∧
      ∀ k i x, ‖u k i x‖ₑ ≤ V k := by
  obtain ⟨δ,hδ,hδ₀,h⟩ := Family.Small.sum hs
  refine ⟨fun k => ENNReal.ofReal (δ k),by simpa using ENNReal.tendsto_ofReal hδ,
    fun k => ENNReal.ofReal_ne_top,fun k i x => ?_⟩
  by_cases hx : x ∈ box m 2
  · rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    refine (single_le_sum (f := fun i' => ‖u k i' x‖)
      (fun _ _ => norm_nonneg _) (mem_univ i)).trans ?_
    simpa only [pow_zero,mul_one] using (le_abs_self _).trans (h k x hx)
  · rw [hz k i x hx,eNorm_zero]
    exact bot_le

lemma sn_bound {q : ℝ} (hq : 0 < q) {d : ℕ} (hd : (d:ℝ) * q = 3)
    {w : ℕ → 𝓢(E,ℂ)} (hz : ∀ k, ∀ x ∉ box m 2, w k x = 0)
    (hb : S.Bound (box m 2) d (fun k x => ‖w k x‖)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ k, sn q (w k) ≤ A := by
  obtain ⟨C,hC,h⟩ := hb
  obtain ⟨M,hM,he⟩ := critical_energy S _ (compact_box m 2)
  refine ⟨ENNReal.ofReal C * M ^ (1/q), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hM),fun k => ?_⟩
  refine ((originTile m).sn_energy S k (w k) hC hq d hd (hz k) ?_).trans ?_
  · intro x hx
    simpa only [abs_norm,origin_phys] using h k x hx
  · refine mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by positivity : 0 ≤ 1/q)) _
    simp only [Tile.energy,origin_phys]
    exact he k

lemma uniform_bound {ι : Type} [Fintype ι] {u : ℕ → ι → ℝ≥0∞}
    (h : ∀ i, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ k, u k i ≤ A) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ k i, u k i ≤ M := by
  choose A hA ha using h
  exact ⟨∑ i, A i,ENNReal.sum_ne_top.mpr (fun i _ => hA i),
    fun k i => (ha i k).trans (single_le_sum (f := A) (fun _ _ => bot_le) (mem_univ _))⟩

lemma grad_bound {w : ℕ → 𝓢(E,ℂ)} (hz : ∀ k, ∀ x ∉ box m 2, w k x = 0)
    (hb : ∀ a : Fin m, S.Bound (box m 2) 1 (fun k x => ‖dj a (w k) x‖)) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ k, Mixed.grad 3 (w k) ≤ A := by
  have h (a : Fin m) := sn_bound (w := fun k => dj a (w k)) (q := 3)
    (by norm_num) (by norm_num : ((1:ℕ):ℝ) * 3 = 3)
    (fun k _ hx => Tile.dj_zero a (hz k) hx) (hb a)
  choose A hA ha using h
  exact ⟨∑ a, A a,ENNReal.sum_ne_top.mpr (fun a _ => hA a),
    fun k => sum_le_sum fun a _ => ha a k⟩

variable (H : CompactFlat S)

lemma field_small :
    ∃ V : ℕ → ℝ≥0∞, Tendsto V atTop (𝓝 0) ∧ (∀ k, V k ≠ ⊤) ∧
      ∀ k P x, ‖H.wave k P x‖ₑ ≤ V k := by
  refine uniform_small (S := S) ?_ fun k P _ hx => H.wave_zero k P hx
  intro P
  simpa only [Family.Small,wave,Cut.sch_apply,field,Complex.norm_real,Real.norm_eq_abs,
    abs_abs] using S.small_H (compact_box m 2) P.1 P.2

lemma field_grad :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ k P, Mixed.grad 3 (H.wave k P) ≤ M := by
  refine uniform_bound fun P => grad_bound (S := S) (w := fun k => H.wave k P)
    (fun k _ hx => H.wave_zero k P hx) ?_
  intro a
  simpa only [Family.Bound,H.slope,Complex.norm_real,Real.norm_eq_abs,abs_abs] using
    S.bound_U (compact_box m 2) a P.1 P.2

lemma coeff_small :
    ∃ U : ℕ → ℝ≥0∞, Tendsto U atTop (𝓝 0) ∧ (∀ k, U k ≠ ⊤) ∧
      ∀ k i j x, ‖H.perturbation k i j x‖ₑ ≤ U k := by
  have hs (i j : J) : S.Small (box m 2) 0
      (fun k x => ‖H.perturbation k i j x‖) := by
    have hu := S.small_of_joint (compact_box m 2) (f := fun t x =>
      symCoefB (S.b t x) i.1 j.1 i.2 j.2 - symCoefB minkowskiMetric i.1 j.1 i.2 j.2)
      ((S.continuous_symCoefB _ _ _ _).sub continuous_const) (fun x => by
        rw [Family.b_lim,H.flat,sub_self])
    simpa only [Family.Small,H.perturbation_apply,Complex.norm_real,Real.norm_eq_abs,abs_abs,
      Family.b_coe] using hu
  obtain ⟨U,hU,hU',h⟩ := uniform_small (ι := J × J) (S := S) (u := fun k (p : J × J) => H.perturbation k p.1 p.2)
    (fun p : J × J => hs p.1 p.2) (fun k p _ hx => H.perturbation_zero k _ _ hx)
  exact ⟨U,hU,hU',fun k i j => h k (i,j)⟩

lemma coeff_grad :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ k i j, Mixed.grad 3 (H.perturbation k i j) ≤ M := by
  obtain ⟨C,hC,hb⟩ := Tile.D_delta_bound S (compact_box m 2)
  have hg (i j : J) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ k,
      Mixed.grad 3 (H.perturbation k i j) ≤ M := by
    refine grad_bound (S := S) (w := fun k => H.perturbation k i j)
      (fun k _ hx => H.perturbation_zero k i j hx) fun a => ⟨C,hC,fun k x hx => ?_⟩
    change |‖dS (H.increment k i j).sch a x‖| ≤ _
    rw [Cut.dS_apply,abs_norm,Complex.norm_real,Real.norm_eq_abs,pow_one]
    have hd := hb (originTile m) k minkowskiMetric i j a x (by rwa [origin_phys])
    rw [origin_phys,show (originTile m).radius = 1 from rfl,one_mul] at hd
    exact hd
  obtain ⟨M,hM,h⟩ := uniform_bound (ι := J × J) (u := fun k (p : J × J) => Mixed.grad 3 (H.perturbation k p.1 p.2))
    (fun p : J × J => hg p.1 p.2)
  exact ⟨M,hM,fun k i j => h k (i,j)⟩

lemma forcing_zero (k : ℕ) (P : FI m) {x : E} (hx : x ∉ box m 2) :
    Mixed.forcing (Principal.frozen minkowskiMetric) (H.perturbation k) (H.wave k) P x = 0 := by
  rw [Mixed.forcing,sum_apply]
  refine sum_eq_zero fun a _ => Tile.dj_zero a ?_ hx
  intro y hy
  rw [sum_apply]
  refine sum_eq_zero fun j _ => ?_
  have h := Tile.dj_zero j.1 (u := H.wave k j.2) (fun z hz => H.wave_zero k _ hz) hy
  simp only [Mixed.flux,Mixed.slope,add_apply,smul_apply,smul_eq_mul,smul2_apply,h,mul_zero,
    add_zero]

lemma forcing_bound :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ k P, sn (3/2) (Mixed.forcing
      (Principal.frozen minkowskiMetric) (H.perturbation k) (H.wave k) P) ≤ M := by
  refine uniform_bound fun P => sn_bound (S := S) (q := 3/2) (d := 2)
    (w := fun k => Mixed.forcing (Principal.frozen minkowskiMetric) (H.perturbation k)
      (H.wave k) P) (by norm_num) (by norm_num) (fun k _ hx => H.forcing_zero k P hx) ?_
  simpa only [Family.Bound,H.forcing_eq,Cut.sch_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_abs] using S.bound_force (compact_box m 2) (window m) P

theorem M9 :
    Nonempty (M9Sequence 3 (Principal.frozen minkowskiMetric) H.perturbation H.wave) := by
  obtain ⟨V,hV,_,hv⟩ := H.field_small
  obtain ⟨U,hU,hU',hu⟩ := H.coeff_small
  obtain ⟨A,hA,ha⟩ := H.coeff_grad
  obtain ⟨B,hB,hb⟩ := H.field_grad
  obtain ⟨C,hC,hc⟩ := H.forcing_bound
  refine ⟨⟨box m 2,(compact_box _ _).measure_lt_top.ne,fun k P => ?_,A + B + C,
    by finiteness,U,hU',hU,V,hv,hV,fun k => ⟨H.symmetric k,hu k,?_,?_,?_⟩⟩⟩
  · exact closure_minimal (fun x hx => by_contra fun hh => hx (H.wave_zero k P hh))
      (compact_box _ _).isClosed
  · exact fun i j => (ha k i j).trans (le_self_add.trans le_self_add)
  · exact fun P => (hb k P).trans (le_add_self.trans le_self_add)
  · exact fun P => (hc k P).trans le_add_self

end CompactFlat

end VacuumTransport.Endpoint
