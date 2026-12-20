module

public import VacuumTransport.VacuumSequence.OpenChart
public import VacuumTransport.VacuumSequence.TileEnergy

/-!
# Passing from the metric bound to the perturbation bound

On a full chart (M1) bounds both the normalized energy and the cubic
energy of the difference with the smooth background. On any open
chart the approximating metrics are uniformly bounded on compacts.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Finset
open scoped ENNReal ContDiff

namespace VacuumTransport.Microlocal.VacuumSequence.OpenChart
variable {m : ℕ} [NeZero m] {p : ℝ} (S : OpenChart m p)

theorem uniform_bound {K : Set (Rm m)} (hK : IsCompact K) (hs : K ⊆ S.dom) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, x ∈ K → ∀ i j, |(S.G k x).mat i j| ≤ C := by
  have he (i j : Fin m) : ∃ C : ℝ, ∀ k x, x ∈ K → |(S.G k x).mat i j| ≤ C := by
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn ((S.reg i j).continuousOn.mono hs)
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((Metric.tendstoUniformlyOn_iff.mp (S.local_uniform i j K hK hs)) 1 one_pos)
    choose D hD using fun k => hK.exists_bound_of_continuousOn ((S.regG k i j).continuousOn.mono hs)
    obtain ⟨C,hC⟩ := ((finite_lt_nat N).image D).bddAbove
    refine ⟨max C (B+1), fun k x hx => ?_⟩
    rw [← Real.norm_eq_abs]
    rcases lt_or_ge k N with hk | hk
    · exact ((hD k x hx).trans (hC ⟨k,hk,rfl⟩)).trans (le_max_left _ _)
    · have hd := hN k hk x hx
      rw [dist_comm, Real.dist_eq] at hd
      apply le_trans _ (le_max_right _ _)
      rw [Real.norm_eq_abs]
      have h := hB x hx
      rw [Real.norm_eq_abs] at h
      exact (abs_le.mpr ⟨by linarith [(abs_lt.mp hd).1,(abs_le.mp h).1],
        by linarith [(abs_lt.mp hd).2,(abs_le.mp h).2]⟩)
  choose D hD using he
  obtain ⟨C,hC⟩ := (Set.finite_range (Function.uncurry D)).bddAbove
  exact ⟨max 0 C, le_max_left _ _, fun k x hx i j =>
    ((hD i j k x hx).trans (hC ⟨(i,j),rfl⟩)).trans (le_max_right _ _)⟩

lemma full_regular {g : Rm m → LorentzMetric m}
    (hr : ∀ i j, ContDiffOn ℝ ∞ (fun x => (g x).mat i j) S.dom) (hall : S.dom = Set.univ) :
    Reg (chart g) := by
  rw [hall] at hr
  exact fun i j => (contDiffOn_univ.mp (hr i j)).comp (coord m).symm.contDiff

omit [NeZero m] in
lemma continuous_size {g : Field m} (hg : Reg g) :
    Continuous fun x => arrAbs (dgF g (coord m x)) := by
  unfold arrAbs
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ((hg.dg a i j).comp (coord m).contDiff).continuous.abs

def size (k : ℕ) (x : Rm m) : ℝ :=
  1 + arrAbs (dgF (chart (S.G k) - chart S.g) (coord m x))

lemma size_ge (k : ℕ) (x : Rm m) : 1 ≤ S.size k x :=
  le_add_of_nonneg_right (arrAbs_nonneg _)

lemma energy (hp : 3 < p) (hall : S.dom = Set.univ) (K : Set (Rm m)) (hK : IsCompact K) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ k, (∫⁻ x in K, ENNReal.ofReal (S.size k x) ^ p) ≤ L := by
  have h0 : 0 ≤ p := by linarith
  have h1 : 1 ≤ p := by linarith
  have hg := S.full_regular S.reg hall
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (continuous_size hg).continuousOn
  obtain ⟨B,hB,hb⟩ := S.gradient K hK (by rw [hall]; exact subset_univ _)
  let M := ENNReal.ofReal (1 + C) ^ p
  let A : ℝ≥0∞ := 2 ^ (p-1)
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg h0 ENNReal.ofReal_ne_top
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr h1) (by finiteness)
  refine ⟨A * (M * volume K + B), ENNReal.mul_ne_top hA
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hM hK.measure_lt_top.ne, hB⟩), fun k => ?_⟩
  let u x := arrAbs (dgF (chart (S.G k)) (coord m x))
  calc
    _ ≤ ∫⁻ x in K, A * (M + ENNReal.ofReal (u x) ^ p) := by
      refine setLIntegral_mono' hK.measurableSet fun x hx => ?_
      have hs : S.size k x ≤ 1 + C + u x := by
        rw [size, (S.full_regular (S.regG k) hall).dg_sub hg, sub_eq_add_neg]
        have hneg : ∀ Y : Arr m, arrAbs (-Y) = arrAbs Y := by
          intro Y
          simp only [arrAbs, Pi.neg_apply, Matrix.neg_apply, abs_neg]
        have ht := arrAbs_add_le (dgF (chart (S.G k)) (coord m x)) (-dgF (chart S.g) (coord m x))
        rw [hneg] at ht
        have hlim := hC x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (arrAbs_nonneg _)] at hlim
        dsimp only [u]
        linarith
      exact (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal hs).trans
        ENNReal.ofReal_add_le) h0).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ h1)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ hA, lintegral_add_left measurable_const, setLIntegral_const]
      exact mul_le_mul_right (add_le_add_right (hb k) _) _

theorem global_family (hp : 3 < p) (hall : S.dom = Set.univ) :
    ∃ F : Family m, F.EnergyBound p ∧ F.g = S.g ∧ F.G = S.G := by
  have hg := S.full_regular S.reg hall
  have hG := fun k => S.full_regular (S.regG k) hall
  have hv : ∀ k x i j, RicF (chart (S.G k)) x i j = 0 := by
    intro k x i j
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using S.vacuum k ((coord m).symm x)
      (by rw [hall]; exact mem_univ _) i j
  have h3 : ∀ K : Set (Rm m), IsCompact K → ∃ B : ℝ, ∀ k, (∫ x in K, S.size k x ^ 3) ≤ B := by
    intro K hK
    obtain ⟨B,hB,hb⟩ := S.energy hp hall K hK
    refine ⟨B.toReal, fun k => ?_⟩
    have hc : Continuous (S.size k) := continuous_const.add (continuous_size ((hG k).sub hg))
    have hn : ∀ x, 0 ≤ S.size k x := fun x => zero_le_one.trans (S.size_ge k x)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => pow_nonneg (hn x) 3)
      ((hc.pow 3).aestronglyMeasurable)]
    apply ENNReal.toReal_mono hB
    refine (lintegral_mono fun x => ?_).trans (hb k)
    rw [ENNReal.ofReal_pow (hn x), ← ENNReal.rpow_natCast]
    exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr (S.size_ge k x))
      (by exact_mod_cast hp.le)
  exact ⟨⟨S.dim, S.g, S.G, hg, hG, hv,
    fun i j K hK => S.local_uniform i j K hK (by rw [hall]; exact subset_univ _), h3⟩,
    S.energy hp hall, rfl, rfl⟩

end VacuumTransport.Microlocal.VacuumSequence.OpenChart
end
