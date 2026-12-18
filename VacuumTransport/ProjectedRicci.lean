module

public import VacuumTransport.ActionHessian

/-!
# Euclidean gauge projection, the projected-Ricci identity, and null triangles (Prop. comparable)

* For `ξ ≠ 0`, `Gproj ξ U = ξ ⊙ vRec ξ U` is defined on all matrices by the paper's normal-equation
  recovery formula `v = |ξ|⁻²(Uξ − ½|ξ|⁻²(ξ·Uξ)ξ)`, with `Rproj ξ = 1 − Gproj ξ`; on symmetric
  matrices `U`, `Gproj ξ` and `Rproj ξ` are the Euclidean (Frobenius) orthogonal projections onto
  `𝒢_ξ = {ξ ⊙ v}` and its orthogonal complement.
* `projected_ricci`: for `ξ ≠ 0`, `2 R_ξ Ric'_b(ξ) U = q_b(ξ) R_ξ U`, and for `m ≠ 2` the product
  `q_b(ξ) R_ξ U` is an explicit linear function of `P_b(ξ) U` (no division by `q_b(ξ)`), hence
  `P_b(ξ)U_i → 0 ⇒ q_b(ξ) R_ξ U_i → 0`.
* `null_triangle_collinear`: three null covectors summing to zero lie on one null line.
* `antipodal_*`: subtracting `L = D a₁(l)` from an odd, positively 1-homogeneous `a₁` kills the
  value and the first differential at both `±l`, and (for `C²` `a₁`) leaves an `O(|ξ ∓ l|²)`
  remainder.
-/

@[expose] public section

open Finset Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace VacuumTransport

variable {m : ℕ} [NeZero m]

/-! ### Euclidean contractions -/

section euclid

lemma edot_comm (x y : Cov m) : edot x y = edot y x := by
  unfold edot; exact sum_congr rfl fun _ _ => by ring

@[simp] lemma edot_add_left (x x' y : Cov m) : edot (x + x') y = edot x y + edot x' y := by
  unfold edot; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring
@[simp] lemma edot_sub_left (x x' y : Cov m) : edot (x - x') y = edot x y - edot x' y := by
  unfold edot; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; ring
@[simp] lemma edot_smul_left (r : ℝ) (x y : Cov m) : edot (r • x) y = r * edot x y := by
  unfold edot; rw [mul_sum]; exact sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
@[simp] lemma edot_add_right (x y y' : Cov m) : edot x (y + y') = edot x y + edot x y' := by
  rw [edot_comm, edot_add_left, edot_comm y, edot_comm y']
@[simp] lemma edot_sub_right (x y y' : Cov m) : edot x (y - y') = edot x y - edot x y' := by
  rw [edot_comm, edot_sub_left, edot_comm y, edot_comm y']
@[simp] lemma edot_smul_right (r : ℝ) (x y : Cov m) : edot x (r • y) = r * edot x y := by
  rw [edot_comm, edot_smul_left, edot_comm]

@[simp] lemma emv_add (U U' : Mat m) (x : Cov m) : emv (U + U') x = emv U x + emv U' x := by
  funext a; simp only [emv, Matrix.add_apply, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
@[simp] lemma emv_sub (U U' : Mat m) (x : Cov m) : emv (U - U') x = emv U x - emv U' x := by
  funext a; simp only [emv, Matrix.sub_apply, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring
@[simp] lemma emv_smul (r : ℝ) (U : Mat m) (x : Cov m) : emv (r • U) x = r • emv U x := by
  funext a; simp only [emv, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma emv_sym (x y z : Cov m) : emv (sym x y) z = edot y z • x + edot x z • y := by
  funext a
  simp only [emv, sym, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, edot,
    add_mul, sum_add_distrib, sum_mul]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

lemma nsq_pos {ξ : Cov m} (hξ : ξ ≠ 0) : 0 < nsq ξ := by
  have hnn : ∀ i ∈ (univ : Finset (Fin m)), 0 ≤ ξ i * ξ i := fun i _ => mul_self_nonneg _
  obtain ⟨i, hi⟩ : ∃ i, ξ i ≠ 0 := by
    by_contra h; push Not at h; exact hξ (funext h)
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (single_le_sum hnn (mem_univ i))

/-- Frobenius pairing against a gauge tensor: `⟨X, x ⊙ y⟩_F = 2 y·(Xx)` for symmetric `X`. -/
lemma frob_sym_right {X : Mat m} (hX : IsSymmM X) (x y : Cov m) :
    frob X (sym x y) = 2 * edot y (emv X x) := by
  simp only [frob, sym, Matrix.of_apply, mul_add, sum_add_distrib]
  have h1 : ∑ a, ∑ c, X a c * (x a * y c) = ∑ a, ∑ c, y a * (X a c * x c) := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hX]; ring
  have h2 : ∑ a, ∑ c, X a c * (y a * x c) = ∑ a, ∑ c, y a * (X a c * x c) :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h1, h2, ← two_mul]; congr 1; unfold edot emv; simp only [mul_sum]

end euclid

/-! ### The Euclidean gauge projection -/

section proj

variable {ξ : Cov m}

@[simp] lemma vRec_add (U U' : Mat m) : vRec ξ (U + U') = vRec ξ U + vRec ξ U' := by
  funext a; simp only [vRec, emv_add, edot_add_right, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]; ring
@[simp] lemma vRec_smul (r : ℝ) (U : Mat m) : vRec ξ (r • U) = r • vRec ξ U := by
  funext a; simp only [vRec, emv_smul, edot_smul_right, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]; ring
@[simp] lemma vRec_sub (U U' : Mat m) : vRec ξ (U - U') = vRec ξ U - vRec ξ U' := by
  funext a; simp only [vRec, emv_sub, edot_sub_right, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]; ring

@[simp] lemma Gproj_add (U U' : Mat m) : Gproj ξ (U + U') = Gproj ξ U + Gproj ξ U' := by
  simp [Gproj]
@[simp] lemma Gproj_smul (r : ℝ) (U : Mat m) : Gproj ξ (r • U) = r • Gproj ξ U := by
  simp [Gproj]
@[simp] lemma Gproj_sub (U U' : Mat m) : Gproj ξ (U - U') = Gproj ξ U - Gproj ξ U' := by
  simp [Gproj]
@[simp] lemma Rproj_add (U U' : Mat m) : Rproj ξ (U + U') = Rproj ξ U + Rproj ξ U' := by
  simp only [Rproj, Gproj_add]; abel
@[simp] lemma Rproj_smul (r : ℝ) (U : Mat m) : Rproj ξ (r • U) = r • Rproj ξ U := by
  simp only [Rproj, Gproj_smul, smul_sub]
@[simp] lemma Rproj_sub (U U' : Mat m) : Rproj ξ (U - U') = Rproj ξ U - Rproj ξ U' := by
  simp only [Rproj, Gproj_sub]; abel
@[simp] lemma Rproj_neg (U : Mat m) : Rproj ξ (-U) = - Rproj ξ U := by
  have := Rproj_smul (ξ := ξ) (-1) U; simpa using this

/-- The recovery formula inverts `v ↦ ξ ⊙ v`. -/
theorem vRec_sym (hξ : ξ ≠ 0) (w : Cov m) : vRec ξ (sym ξ w) = w := by
  have hn := (nsq_pos hξ).ne'
  funext a
  simp only [vRec, emv_sym, edot_add_right, edot_smul_right, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul]
  unfold nsq at hn ⊢
  rw [edot_comm ξ w]
  field_simp; ring

theorem Gproj_gauge (hξ : ξ ≠ 0) (w : Cov m) : Gproj ξ (sym ξ w) = sym ξ w := by
  rw [Gproj, vRec_sym hξ]

/-- `R_ξ (ξ ⊙ v) = 0`. -/
theorem Rproj_gauge (hξ : ξ ≠ 0) (w : Cov m) : Rproj ξ (sym ξ w) = 0 := by
  rw [Rproj, Gproj_gauge hξ, sub_self]

theorem Gproj_idem (hξ : ξ ≠ 0) (U : Mat m) : Gproj ξ (Gproj ξ U) = Gproj ξ U :=
  Gproj_gauge hξ _

/-- `R_ξ² = R_ξ`. -/
theorem Rproj_idem (hξ : ξ ≠ 0) (U : Mat m) : Rproj ξ (Rproj ξ U) = Rproj ξ U := by
  have : Gproj ξ (Rproj ξ U) = 0 := by rw [Rproj, Gproj_sub, Gproj_idem hξ, sub_self]
  rw [Rproj, this, sub_zero]

/-- `R_ξ U` is annihilated by `ξ` (Euclidean contraction) — the normal equations. -/
theorem emv_Rproj (hξ : ξ ≠ 0) (U : Mat m) : emv (Rproj ξ U) ξ = 0 := by
  have hn := (nsq_pos hξ).ne'
  funext a
  simp only [Rproj, Gproj, vRec, emv_sub, emv_sym, edot_sub_left, edot_smul_left,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  unfold nsq at hn ⊢
  field_simp; rw [edot_comm (emv U ξ) ξ]; ring

lemma Rproj_isSymm {U : Mat m} (hU : IsSymmM U) : IsSymmM (Rproj ξ U) :=
  isSymm_sub hU (sym_isSymm _ _)

/-- **Orthogonality on symmetric tensors**: for `ξ ≠ 0` and symmetric `U`, `R_ξ U ⊥ 𝒢_ξ` in the
Frobenius inner product, so on the symmetric matrix subspace `G_ξ` is the orthogonal projection onto
`𝒢_ξ`. -/
theorem frob_Rproj_gauge (hξ : ξ ≠ 0) {U : Mat m} (hU : IsSymmM U) (w : Cov m) :
    frob (Rproj ξ U) (sym ξ w) = 0 := by
  rw [frob_sym_right (Rproj_isSymm hU), emv_Rproj hξ]; simp [edot]

theorem Rproj_eq_zero_iff (hξ : ξ ≠ 0) (U : Mat m) : Rproj ξ U = 0 ↔ ∃ v, U = sym ξ v := by
  constructor
  · intro h; exact ⟨vRec ξ U, sub_eq_zero.mp h⟩
  · rintro ⟨v, rfl⟩; exact Rproj_gauge hξ v

end proj

/-! ### The projected-Ricci identity (Step 2 of Prop. comparable) -/

/-- **Projected Ricci identity**: `2 R_ξ Ric'_b(ξ) U = q_b(ξ) R_ξ U`. -/
theorem projected_ricci {ξ : Cov m} (hξ : ξ ≠ 0) (U : Mat m) :
    (2 : ℝ) • Rproj ξ (Ric ξ U) = qb ξ • Rproj ξ U := by
  rw [← Rproj_smul, two_Ric, Rproj_sub, Rproj_smul, Rproj_gauge hξ, sub_zero]

/-- The linear map `X ↦ −2 R_ξ (trRev⁻¹ X^♭♭)`, which sends `P_b(ξ) U` to `q_b(ξ) R_ξ U`.
Its definition involves only `|ξ|⁻²`, never `q_b(ξ)⁻¹`. -/
def QL (ξ : Cov m) : Mat m →ₗ[ℝ] Mat m where
  toFun X := (-2 : ℝ) • Rproj ξ (trRevInv (raise X))
  map_add' X Y := by simp [smul_add]
  map_smul' r X := by simp [smul_comm r]

/-- `q_b(ξ) R_ξ U` is an explicit linear function of `P_b(ξ) U`, with no division by `q_b(ξ)`. -/
theorem q_Rproj_eq_QL_Pop (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0) (U : Mat m) :
    qb ξ • Rproj ξ U = QL ξ (Pop ξ U) := by
  rw [← projected_ricci hξ, Ric_eq_neg_trRevInv_raise_Pop hm, Rproj_neg]
  simp [QL]

/-- **No-division transfer**: `P_b(ξ) U_i → 0 ⟹ q_b(ξ) R_ξ U_i → 0`. -/
theorem tendsto_q_Rproj_of_tendsto_Pop (hm : (m : ℝ) ≠ 2) {ξ : Cov m} (hξ : ξ ≠ 0)
    {ι : Type*} {l : Filter ι} {U : ι → Mat m}
    (hP : Tendsto (fun i => Pop ξ (U i)) l (𝓝 0)) :
    Tendsto (fun i => qb ξ • Rproj ξ (U i)) l (𝓝 0) := by
  have hc : Continuous (QL ξ) := LinearMap.continuous_of_finiteDimensional _
  have := (hc.tendsto 0).comp hP
  simp only [map_zero] at this
  refine this.congr fun i => ?_
  simp only [Function.comp]; rw [q_Rproj_eq_QL_Pop hm hξ]

/-! ### Lorentzian null triangles are collinear -/

/-- Polarisation: `q(x + y) = q(x) + q(y) + 2 b⁻¹(x, y)`. -/
lemma qb_add (x y : Cov m) : qb (x + y) = qb x + qb y + 2 * bdot x y := by
  simp only [qb, bdot_add_left, bdot_add_right, bdot_comm y x]; ring

/-- **Null-triangle collinearity**: if `ξ₁ + ξ₂ + ξ₃ = 0` with all three null for the Minkowski
metric, then all three are multiples of one null covector `l`.  (Equality case of the reverse
Cauchy–Schwarz inequality: `t₂ξ₁ − t₁ξ₂` is a null covector with vanishing time component.) -/
theorem null_triangle_collinear {ξ₁ ξ₂ ξ₃ : Cov m} (h₁ : qb ξ₁ = 0) (h₂ : qb ξ₂ = 0)
    (h₃ : qb ξ₃ = 0) (hs : ξ₁ + ξ₂ + ξ₃ = 0) :
    ∃ l : Cov m, qb l = 0 ∧ ∃ c₁ c₂ c₃ : ℝ, ξ₁ = c₁ • l ∧ ξ₂ = c₂ • l ∧ ξ₃ = c₃ • l := by
  have h3e : ξ₃ = -(ξ₁ + ξ₂) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs
  have hb : bdot ξ₁ ξ₂ = 0 := by
    have := h₃; rw [h3e, qb, bdot_neg_left, bdot_neg_right, neg_neg, ← qb, qb_add, h₁, h₂] at this
    linarith
  -- the time-free combination `w = t₂ ξ₁ − t₁ ξ₂` is null, hence zero
  set w := ξ₂ 0 • ξ₁ - ξ₁ 0 • ξ₂ with hw
  have hqw : qb w = 0 := by
    simp only [hw, qb, bdot_sub_left, bdot_sub_right, bdot_smul_left, bdot_smul_right]
    rw [bdot_comm ξ₂ ξ₁, hb, ← qb, ← qb, h₁, h₂]; ring
  have hw0 : w 0 = 0 := by simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hwz : w = 0 := by
    by_contra hne; exact time_ne_zero_of_null hqw hne hw0
  have hrel : ξ₂ 0 • ξ₁ = ξ₁ 0 • ξ₂ := sub_eq_zero.mp hwz
  by_cases hz : ξ₁ = 0
  · refine ⟨ξ₂, h₂, 0, 1, -1, by simp [hz], by simp, ?_⟩
    rw [h3e, hz]; simp
  · have ht : ξ₁ 0 ≠ 0 := time_ne_zero_of_null h₁ hz
    refine ⟨ξ₁, h₁, 1, ξ₂ 0 / ξ₁ 0, -1 - ξ₂ 0 / ξ₁ 0, by simp, ?_, ?_⟩
    · funext i
      have := congrFun hrel i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      field_simp; linarith
    · funext i
      have := congrFun hrel i
      have h3i := congrFun h3e i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.add_apply] at this h3i ⊢
      rw [h3i]; field_simp; linarith

/-! ### Antipodal linear subtraction for odd, 1-homogeneous angular symbols -/

section antipodal

variable {a₁ : Cov m → ℝ} {l : Cov m}

/-- Euler's identity `D a₁(l) · l = a₁(l)` for a positively 1-homogeneous `a₁`. -/
theorem euler_homogeneous (hhom : ∀ t : ℝ, 0 < t → ∀ x, a₁ (t • x) = t * a₁ x)
    (hd : DifferentiableAt ℝ a₁ l) : fderiv ℝ a₁ l l = a₁ l := by
  have h1 : HasDerivAt (fun t : ℝ => a₁ (t • l)) (fderiv ℝ a₁ l l) 1 := by
    have hl : HasDerivAt (fun t : ℝ => t • l) l 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const l
    have hf : HasFDerivAt a₁ (fderiv ℝ a₁ l) ((1 : ℝ) • l) := by
      rw [one_smul]; exact hd.hasFDerivAt
    exact hf.comp_hasDerivAt (1 : ℝ) hl
  have h2 : HasDerivAt (fun t : ℝ => a₁ (t • l)) (a₁ l) 1 := by
    have hlin : HasDerivAt (fun t : ℝ => t * a₁ l) (a₁ l) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (a₁ l)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hhom t ht l
  exact h1.unique h2

/-- For odd `a₁`, `D a₁(−l) = D a₁(l)`. -/
theorem hasFDerivAt_odd_neg (hodd : ∀ x, a₁ (-x) = - a₁ x) (hd : DifferentiableAt ℝ a₁ l) :
    HasFDerivAt a₁ (fderiv ℝ a₁ l) (-l) := by
  have hcomp : HasFDerivAt (fun x => a₁ (-x)) ((fderiv ℝ a₁ l).comp (-ContinuousLinearMap.id ℝ _))
      (-l) := by
    have hneg : HasFDerivAt (fun x : Cov m => -x) (-ContinuousLinearMap.id ℝ (Cov m)) (-l) :=
      (hasFDerivAt_id _).neg
    have hf : HasFDerivAt a₁ (fderiv ℝ a₁ l) (-(-l)) := by rw [neg_neg]; exact hd.hasFDerivAt
    exact hf.comp (-l) hneg
  have h2 := hcomp.neg
  have hfun : (-fun x => a₁ (-x)) = a₁ := by funext x; simp [hodd]
  rw [hfun] at h2
  convert h2 using 1
  ext v; simp

/-- The subtracted linear symbol `L(ξ) = D a₁(l) · ξ`. -/
def Lsub (a₁ : Cov m → ℝ) (l : Cov m) : Cov m →L[ℝ] ℝ := fderiv ℝ a₁ l

/-- `Σ L(ξ_j) = 0` on the resonance plane `ξ₁ + ξ₂ + ξ₃ = 0`. -/
theorem antipodal_sum_zero {ξ₁ ξ₂ ξ₃ : Cov m} (hs : ξ₁ + ξ₂ + ξ₃ = 0) :
    Lsub a₁ l ξ₁ + Lsub a₁ l ξ₂ + Lsub a₁ l ξ₃ = 0 := by
  rw [← map_add, ← map_add, hs, map_zero]

/-- The subtracted symbol vanishes at both `+l` and `−l`. -/
theorem antipodal_value_zero (hodd : ∀ x, a₁ (-x) = - a₁ x)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x, a₁ (t • x) = t * a₁ x) (hd : DifferentiableAt ℝ a₁ l) :
    a₁ l - Lsub a₁ l l = 0 ∧ a₁ (-l) - Lsub a₁ l (-l) = 0 := by
  have he := euler_homogeneous hhom hd
  refine ⟨by rw [Lsub, he, sub_self], ?_⟩
  rw [hodd, map_neg, Lsub, he]; ring

/-- The first differential of `a₁ − L` vanishes at both `+l` and `−l`. -/
theorem antipodal_deriv_zero (hodd : ∀ x, a₁ (-x) = - a₁ x) (hd : DifferentiableAt ℝ a₁ l) :
    fderiv ℝ (fun x => a₁ x - Lsub a₁ l x) l = 0 ∧
      fderiv ℝ (fun x => a₁ x - Lsub a₁ l x) (-l) = 0 := by
  have hL : ∀ y, HasFDerivAt (fun x => Lsub a₁ l x) (Lsub a₁ l) y :=
    fun y => (Lsub a₁ l).hasFDerivAt
  have h1 : HasFDerivAt (fun x => a₁ x - Lsub a₁ l x) (fderiv ℝ a₁ l - Lsub a₁ l) l :=
    hd.hasFDerivAt.sub (hL l)
  have h2 : HasFDerivAt (fun x => a₁ x - Lsub a₁ l x) (fderiv ℝ a₁ l - Lsub a₁ l) (-l) :=
    (hasFDerivAt_odd_neg hodd hd).sub (hL (-l))
  exact ⟨by rw [h1.fderiv, Lsub, sub_self], by rw [h2.fderiv, Lsub, sub_self]⟩

/-- **Second-order vanishing at `+l`**: for `C²` `a₁`, `a₁ − L = O(|ξ − l|²)` near `l`. -/
theorem antipodal_isBigO_plus (hhom : ∀ t : ℝ, 0 < t → ∀ x, a₁ (t • x) = t * a₁ x)
    (hc : ContDiffAt ℝ 2 a₁ l) :
    (fun x => a₁ x - Lsub a₁ l x) =O[𝓝 l] (fun x => ‖x - l‖ ^ 2) := by
  have hd : DifferentiableAt ℝ a₁ l := hc.differentiableAt (by norm_num)
  have he := euler_homogeneous hhom hd
  -- the derivative is locally Lipschitz
  have hc1 : ContDiffAt ℝ 1 (fderiv ℝ a₁) l := hc.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := hc1.exists_lipschitzOnWith
  have hev : ∀ᶠ y in 𝓝 l, ContDiffAt ℝ 2 a₁ y := hc.eventually (by simp)
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.ball l r ⊆ t ∩ {y | ContDiffAt ℝ 2 a₁ y} :=
    Metric.mem_nhds_iff.mp (inter_mem ht hev)
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [Metric.ball_mem_nhds l hr] with x hx
  set ρ := ‖x - l‖
  have hρ : ρ < r := by simpa [ρ, dist_eq_norm] using hx
  have hsub : Metric.closedBall l ρ ⊆ Metric.ball l r := Metric.closedBall_subset_ball hρ
  have hdiff : ∀ y ∈ Metric.closedBall l ρ, DifferentiableAt ℝ a₁ y := fun y hy =>
    (show ContDiffAt ℝ 2 a₁ y from (hball (hsub hy)).2).differentiableAt (by norm_num)
  have hbound : ∀ y ∈ Metric.closedBall l ρ, ‖fderiv ℝ a₁ y - Lsub a₁ l‖ ≤ K * ρ := by
    intro y hy
    have hy' := (hball (hsub hy)).1
    have hl' : l ∈ t := (hball (Metric.mem_ball_self hr)).1
    have := hK.dist_le_mul y hy' l hl'
    rw [dist_eq_norm] at this
    calc ‖fderiv ℝ a₁ y - Lsub a₁ l‖ ≤ K * dist y l := this
      _ ≤ K * ρ := by
        gcongr; simpa [dist_eq_norm, ρ] using hy
  have hxmem : x ∈ Metric.closedBall l ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have hmvt := (convex_closedBall l ρ).norm_image_sub_le_of_norm_fderiv_le' hdiff hbound
    (Metric.mem_closedBall_self (norm_nonneg _)) hxmem
  have hval : a₁ x - a₁ l - Lsub a₁ l (x - l) = a₁ x - Lsub a₁ l x := by
    rw [map_sub, Lsub, he]; ring
  rw [hval] at hmvt
  calc ‖a₁ x - Lsub a₁ l x‖ ≤ K * ρ * ρ := hmvt
    _ = K * ‖‖x - l‖ ^ 2‖ := by simp [ρ, sq]; ring

/-- **Second-order vanishing at `−l`**: by oddness, `a₁ − L = O(|ξ + l|²)` near `−l`. -/
theorem antipodal_isBigO_minus (hodd : ∀ x, a₁ (-x) = - a₁ x)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x, a₁ (t • x) = t * a₁ x) (hc : ContDiffAt ℝ 2 a₁ l) :
    (fun x => a₁ x - Lsub a₁ l x) =O[𝓝 (-l)] (fun x => ‖x + l‖ ^ 2) := by
  have hplus := antipodal_isBigO_plus hhom hc
  have hneg : Tendsto (fun x : Cov m => -x) (𝓝 (-l)) (𝓝 l) := by
    simpa using (continuous_neg.tendsto (-l))
  have := hplus.comp_tendsto hneg
  have h2 : (fun x => -(a₁ x - Lsub a₁ l x)) =O[𝓝 (-l)] (fun x => ‖x + l‖ ^ 2) := by
    refine (this.congr_left fun x => ?_).congr_right fun x => ?_
    · simp only [Function.comp, hodd, map_neg]; ring
    · simp only [Function.comp]; rw [← norm_neg]; congr 2; abel
  exact h2.of_neg_left

end antipodal

end VacuumTransport

end
