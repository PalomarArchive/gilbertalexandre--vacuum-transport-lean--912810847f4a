module

public import VacuumTransport.VacuumSequence.TileSystem

/-!
# Metric coefficients on good tiles

The variation of the symmetric Hessian in a normalized chart gains the radius.
Moving the basepoint and varying the metric commute in the limit, uniformly on
the support of the outer cutoff.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Finset
open scoped ContDiff ENNReal SchwartzMap

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}
local notation "E" => Rm m
local notation "J" => (Fin m × FI m)

namespace Tile

variable (T : Tile m)

lemma D_phys {f : E → ℝ} (hf : Smooth f) (a : Fin m) (y : E) :
    D a (f ∘ T.phys) y = T.radius * D a f (T.phys y) := by
  have hp : HasFDerivAt T.phys (T.radius • ContinuousLinearMap.id ℝ E) y :=
    ((hasFDerivAt_id y).const_smul T.radius).const_add T.center
  rw [D, D, (((hf.differentiable (by simp) _).hasFDerivAt).comp y hp).fderiv,
    ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_eq_mul]
  rfl

variable [NeZero m] (S : Family m) (k : ℕ) (b : LorentzMetric m)

/-- Coordinate elementary symmetric test direction. -/
def basis (i : J) := rankOne (Pi.single i.1 1) (symPart (Eu i.2))

lemma basis_bound (i : J) : arrAbs (basis i) ≤ 1 := by
  rw [basis, rankOne_symEu, Rescaling.arrAbs_smul]
  refine (mul_le_mul_of_nonneg_left (arrAbs_add_le _ _) (abs_nonneg _)).trans ?_
  rw [arrAbs_unitArr, arrAbs_unitArr]
  norm_num

lemma symCoef_C (i j : J) :
    symCoefB b i.1 j.1 i.2 j.2 = Cform b.mat (basis i) (basis j) := by
  rw [basis, basis, Cform, mat_inv_eq, ← b.jb_eq_sqrt, Qpol_rankOne b.inv_symM _ _ _
    (symPart_isSymm _) (symPart_isSymm _)]
  rfl

lemma derivative_symCoef (i j : J) (a : Fin m) (x : E) :
    D a (fun z => symCoefB (S.G k z) i.1 j.1 i.2 j.2) x =
      dCform (S.G k x).mat (S.U k x a) (basis i) (basis j) := by
  let p := fun t : ℝ => chart (S.G k) (coord m x + t • Pi.single a 1)
  have he : p 0 = (S.G k x).mat := by simp [p, chart_pull]
  have hp : HasMatDeriv p (S.U k x a) := hasMatDeriv_g_line (S.regG k).two a
  have hd := hasDerivAt_Cform_path hp (by rw [he]; exact (S.G k x).det_mat_neg.ne)
    (basis i) (basis j)
  rw [he] at hd
  have h₁ : HasDerivAt (fun t : ℝ => symCoefB (S.G k (x + t • ev a)) i.1 j.1 i.2 j.2)
      (D a (fun z => symCoefB (S.G k z) i.1 j.1 i.2 j.2) x) 0 :=
    ((smooth_symCoefB (S.smooth_G k) i.1 j.1 i.2 j.2).differentiable (by simp)
      x).hasFDerivAt.hasLineDerivAt _
  apply h₁.unique
  apply hd.congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [symCoef_C, show p t = (S.G k (x + t • ev a)).mat by
    rw [← chart_pull, map_add, map_smul]; rfl]

lemma D_delta (i j : J) (a : Fin m) (y : E) :
    D a (T.delta S k b i j) y =
      T.radius * dCform (S.G k (T.phys y)).mat (S.U k (T.phys y) a) (basis i) (basis j) := by
  have h := smooth_symCoefB (S.smooth_G k) i.1 j.1 i.2 j.2
  refine (D_sub (h.comp T.smooth_phys)
    (contDiff_const (c := symCoefB b i.1 j.1 i.2 j.2)) a y).trans ?_
  rw [T.D_phys h,
    derivative_symCoef S k i j a]
  simp [D]

theorem D_delta_bound {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Tile m) (k : ℕ) (b : LorentzMetric m) (i j : J) (a : Fin m),
      ∀ y, T.phys y ∈ K →
        |D a (T.delta S k b i j) y| ≤ T.radius * C * S.weight k (T.phys y) := by
  obtain ⟨R, δ, hR, hδ, hC⟩ := S.grid_control hK
  obtain ⟨B,hB,hb⟩ := dCform_uniform_bound (m := m) R δ hδ
  refine ⟨B*(R+1), by positivity, ?_⟩
  intro T k b i j a y hy
  let x := T.phys y
  have hg := hC k x hy
  rw [Family.H, add_sub_cancel] at hg
  have hU : matAbs (S.U k x a) ≤ (R+1) * S.weight k x := by
    refine (matAbs_le_arrAbs _ _).trans ?_
    rw [Family.U, ← S.Y_add_X]
    have hX : arrAbs (S.X x) ≤ R := hg.first
    rw [Family.weight]
    exact (arrAbs_add_le _ _).trans (by nlinarith [arrAbs_nonneg (S.Y k x)])
  have h := hb (toArr (chart (S.G k) (coord m x))) hg.entries hg.det (S.U k x a)
    (basis i) (basis j)
  rw [chart_pull] at h
  rw [D_delta, abs_mul, abs_of_pos T.pos, mul_assoc T.radius]
  apply mul_le_mul_of_nonneg_left _ T.pos.le
  refine h.trans ?_
  calc
    _ ≤ B * ((R + 1) * S.weight k x) * 1 * 1 := by
      have hw := S.weight_pos k x
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hU hB) (basis_bound i)
        (arrAbs_nonneg _) (by positivity)) (basis_bound j) (arrAbs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Convergence at moving centers is uniform on the entire coefficient support.
There is no choice of pointwise representatives of an abstract symbol here. -/
theorem delta_uniform {tiles : ℕ → Tile m} {ν : ℕ → ℕ} {c : E}
    (hν : Tendsto ν atTop atTop)
    (hc : Tendsto (fun n => (tiles n).center) atTop (𝓝 c))
    (hr : Tendsto (fun n => (tiles n).radius) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
      ∀ n, ∀ y ∈ box m 2, ∀ i j, |(tiles n).delta S (ν n) (S.g c) i j y| ≤ ε n := by
  let a : Idx → E := fun t => t.elim c (fun n => (tiles n).center)
  let r : Idx → ℝ := fun t => t.elim 0 (fun n => (tiles n).radius)
  let k' : Idx → Idx := fun t => t.elim limIdx (fun n => (ν n : Idx))
  have ha := (OnePoint.continuous_iff_from_nat a).2 hc
  have hR := (OnePoint.continuous_iff_from_nat r).2 hr
  have hk := (OnePoint.continuous_iff_from_nat k').2 (tendsto_idx.comp hν)
  let q (t : Idx) (y : E) (i j : J) :=
    |symCoefB (S.b (k' t) (a t + r t • y)) i.1 j.1 i.2 j.2 - symCoefB (S.g c) i.1 j.1 i.2 j.2|
  let F := fun t y => ∑ i, ∑ j, q t y i j
  have hF : Continuous (Function.uncurry F) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have he := (S.continuous_symCoefB i.1 j.1 i.2 j.2).comp
      (show Continuous fun t : Idx × E => (k' t.1, a t.1 + r t.1 • t.2) by fun_prop)
    exact (he.sub continuous_const).abs
  have hz (x : E) : F limIdx x = 0 := by
    have h₁ : k' limIdx = limIdx := rfl
    have h₂ : a limIdx = c := rfl
    have h₃ : r limIdx = 0 := rfl
    simp [F, q, h₁, h₂, h₃, Family.b_lim]
  obtain ⟨ε, hε, hε0, he⟩ := sup_small (compact_box m 2) hF hz
  refine ⟨ε, hε, hε0, fun n y hy i j => le_trans ?_ ((le_abs_self _).trans (he n y hy))⟩
  exact (single_le_sum (f := fun j' => q n y i j') (fun _ _ => abs_nonneg _)
    (mem_univ j)).trans (single_le_sum (f := fun i' => ∑ j', q n y i' j')
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))

lemma B_dj (i j : J) (a : Fin m) (y : E) :
    dj a (T.B S k b i j) y = Complex.ofReal
      (D a (outer m).fn y * T.delta S k b i j y +
        (outer m).fn y * D a (T.delta S k b i j) y) := by
  change dS (T.perturbation S k b i j).sch a y = _
  rw [Cut.dS_apply]
  exact congrArg Complex.ofReal (D_mul (outer m).smooth (T.delta_smooth S k b i j) a y)

lemma B_zero (i j : J) {y : E} (hy : y ∉ box m 2) :
    T.B S k b i j y = 0 ∧ ∀ a, dj a (T.B S k b i j) y = 0 := by
  have ho : y ∉ tsupport (outer m).fn := fun h => hy (outer_box h)
  constructor
  · simp only [B_apply, Cut.zero ho, zero_mul, Complex.ofReal_zero]
  · intro a
    rw [B_dj, Cut.zero ho, Cut.D_zero ho, zero_mul, zero_mul, add_zero, Complex.ofReal_zero]

omit [NeZero m] in
lemma outer_bounds (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Rm m,
    |(outer m).fn y| ≤ C ∧ ∀ a, |D a (outer m).fn y| ≤ C := by
  obtain ⟨A,hA⟩ := (outer m).compact.exists_bound_of_continuous (outer m).smooth.continuous
  obtain ⟨B,hB⟩ := ((outer m).compact.iteratedFDeriv (𝕜 := ℝ) 1).exists_bound_of_continuous
    ((outer m).smooth.continuous_iteratedFDeriv (by simp))
  refine ⟨|A| + |B|, by positivity, fun y => ⟨?_, fun a => (D_le _ a y).trans ((hB y).trans ?_)⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (hA y).trans (by linarith [le_abs_self A, abs_nonneg B])
  · linarith [abs_nonneg A, le_abs_self B]

theorem B_bounds {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Tile m) (k : ℕ) (b : LorentzMetric m) (i j : J) (y : E) (ε : ℝ),
      T.phys y ∈ K → |T.delta S k b i j y| ≤ ε →
      ‖T.B S k b i j y‖ ≤ C * ε ∧
      ∀ a, ‖dj a (T.B S k b i j) y‖ ≤ C * (ε + T.radius) * S.weight k (T.phys y) := by
  obtain ⟨A,hA,ha⟩ := outer_bounds m
  obtain ⟨F,hF,hf⟩ := D_delta_bound S hK
  refine ⟨A + A*F, by positivity, fun T k b i j y ε hy he => ?_⟩
  have hε := (abs_nonneg _).trans he
  have h₁ : A ≤ A + A * F := le_add_of_nonneg_right (by positivity)
  have h₂ : A * F ≤ A + A * F := le_add_of_nonneg_left hA
  constructor
  · rw [B_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((ha y).1.trans h₁) he (abs_nonneg _) (by positivity)
  · intro a
    rw [B_dj, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_add, add_mul _ _ (S.weight k (T.phys y))]
    have hw := S.weight_pos k (T.phys y)
    have hr := T.pos
    refine add_le_add ?_ ?_
    · exact (mul_le_mul ((ha y).2 a |>.trans h₁) he (abs_nonneg _) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (S.weight_ge _ _))
    · refine (mul_le_mul (ha y).1 (hf T k b i j a y hy) (abs_nonneg _) hA).trans ?_
      calc
        _ = A * F * T.radius * S.weight k (T.phys y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hr.le) hw.le

end Tile
end VacuumTransport.Microlocal.VacuumSequence
