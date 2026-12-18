module

public import VacuumTransport.ProjectedRicci

/-!
# The subprincipal identity `(M21)` and off-diagonal ideal membership (Lemma offdiag)

* `subprincipal_null_pairing`: at a null covector `n`, `(e·∂_ξ P_b)(n)` paired between two
  elements of `ker P_b(n)` equals `−½ (e·∂_ξ q_b)(n) ⟨U₂°, U₃°⟩_b` with `e·∂_ξ q_b(n) = 2b⁻¹(e,n)`,
  i.e. the null-geodesic bracket `{q_b, a}` weight; it is unchanged modulo gauge.
* `exch_mixed_even` / `mixed_even_vanishes`: for even `r`, high-slot exchange maps the mixed
  integrand to its negative because `D P_b(−n) = −D P_b(n)`, so every exchange-symmetric pairing
  annihilates it; `exch_mixed_odd`: for odd `r` it is exchange-invariant.
* `lorentz_identity`: the infinitesimal Lorentz covariance bilinear factorization
  `b⁻¹(c,n) (a·∂_ξ P_b)(n)(U,W) − b⁻¹(a,n) (c·∂_ξ P_b)(n)(U,W) = −⟨δ_BU, P_b(n)W⟩_F − ⟨δ_BW, P_b(n)U⟩_F`
  for symmetric `U, W`, inducing trilinear membership in `𝒥₂ + 𝒥₃` once `a` depends linearly on `U₁`.
* `psi_mem_ideal_of_bdot_ne_zero`, `psi_mem_ideal_of_qn_ne_zero`, `psi_mem_ideal_of_qe_ne_zero`:
  on each of the three open conditions, `Ψ ∈ 𝒥₁ + 𝒥₂ + 𝒥₃ + 𝒥₄`; `pairing_vanishes` then gives
  `T(Ψ) = 0` for any pairing annihilating the four relations.

Here `Ψ(e,n)(U₁,U₂,U₃) = σ · (−½)(v·∂_ξP_b)(n)(U₂,U₃)` with `v = U₁(n♯,·)` is the form the paper's
case analysis acts on (the paper first reduces `d_bP_b(n)[U₁] ≡ −½ v·∂_ξP_b(n) mod 𝒥₂ + 𝒥₃` by
dilation covariance; that metric-derivative reduction is not part of this file).
-/

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace VacuumTransport

variable {m : ℕ} [NeZero m]

/-! ### `(M21)`: the subprincipal derivative at a null covector -/

/-- The directional derivative `D_λ P_b(ν)|_{ν=n}[e]` is `dP n e`. -/
theorem subprincipal_hasDerivAt (n e : Cov m) (U₂ U₃ : Mat m) :
    HasDerivAt (fun t : ℝ => Pform (n + t • e) U₂ U₃) (dP n e U₂ U₃) 0 :=
  hasDerivAt_Pform n e U₂ U₃

/-- **`(M21)` at a null covector**: tested between two kernel elements, the subprincipal derivative
equals `−½ · (e·∂_ξ q_b)(n) · ⟨U₂°, U₃°⟩_b`, where `e·∂_ξ q_b(n) = 2 b⁻¹(e, n)`. -/
theorem subprincipal_null_pairing (hm : (m : ℝ) ≠ 2) {n : Cov m} (hq : qb n = 0) (hn : n ≠ 0)
    (e : Cov m) {U₂ U₃ : Mat m} (h₂ : IsSymmM U₂) (h₃ : IsSymmM U₃) (hP₂ : Pop n U₂ = 0)
    (hP₃ : Pop n U₃ = 0) :
    dP n e U₂ U₃ = -(1 / 2) * (2 * bdot e n) * ipb (Ucirc n U₂) (Ucirc n U₃) := by
  rw [dP_null_kernel hm hq hn h₂ h₃ hP₂ hP₃ e, bdot_comm n e]

/-- The subprincipal pairing on the null kernel is well defined modulo gauge. -/
theorem subprincipal_mod_gauge {n : Cov m} (e v : Cov m) {U₂ U₃ : Mat m} (h₃ : IsSymmM U₃)
    (hP₃ : Pop n U₃ = 0) : dP n e (U₂ + sym n v) U₃ = dP n e U₂ U₃ := by
  have h := dP_gauge n e v h₃
  rw [Pform_symm, ← frob_Pop _ _ (sym_isSymm _ _), hP₃] at h
  simp only [frob, Matrix.zero_apply, mul_zero, sum_const_zero, add_zero] at h
  rw [dP_add_left, h, add_zero]

/-! ### Parity under high-slot exchange -/

/-- Angular test functions `Φ(e, n)(U₁, U₂, U₃)`. -/
abbrev Test (m : ℕ) := Cov m → Cov m → Tri m

/-- High-slot exchange combined with reversal of `n`: `Φ ↦ Φ^∨` with slots 2, 3 swapped. -/
def exch (Φ : Test m) : Test m := fun e n U₁ U₂ U₃ => Φ e (-n) U₁ U₃ U₂

/-- The mixed-test integrand `f(e) r(n) ℓ(U₁) (e·∂_ξ P_b)(n)(U₂, U₃)`. -/
def mixedTest (f r : Cov m → ℝ) (ℓ : Mat m → ℝ) : Test m :=
  fun e n U₁ U₂ U₃ => f e * r n * ℓ U₁ * dP n e U₂ U₃

/-- Even `r`: high-slot exchange maps the mixed integrand to its negative. -/
theorem exch_mixed_even (f r : Cov m → ℝ) (ℓ : Mat m → ℝ) (hr : ∀ n, r (-n) = r n) :
    exch (mixedTest f r ℓ) = - mixedTest f r ℓ := by
  funext e n U₁ U₂ U₃
  simp only [exch, mixedTest, hr, dP_neg_base, dP_symm n e U₃ U₂, Pi.neg_apply]; ring

/-- Odd `r`: the mixed integrand is exchange-invariant (no cancellation). -/
theorem exch_mixed_odd (f r : Cov m → ℝ) (ℓ : Mat m → ℝ) (hr : ∀ n, r (-n) = - r n) :
    exch (mixedTest f r ℓ) = mixedTest f r ℓ := by
  funext e n U₁ U₂ U₃
  simp only [exch, mixedTest, hr, dP_neg_base, dP_symm n e U₃ U₂]; ring

/-- Any linear pairing invariant under high-slot exchange annihilates the even mixed integrand. -/
theorem mixed_even_vanishes (T : Test m →ₗ[ℝ] ℝ) (hT : ∀ Φ, T (exch Φ) = T Φ)
    (f r : Cov m → ℝ) (ℓ : Mat m → ℝ) (hr : ∀ n, r (-n) = r n) :
    T (mixedTest f r ℓ) = 0 := by
  have h := hT (mixedTest f r ℓ)
  rw [exch_mixed_even f r ℓ hr, map_neg] at h
  linarith

/-! ### Infinitesimal Lorentz covariance -/

/-- `Bᵀx` for the infinitesimal Lorentz generator `Bᵀ = a ⊗ c♯ − c ⊗ a♯`. -/
def lvec (a c x : Cov m) : Cov m := bdot c x • a - bdot a x • c
section lorentz

variable (a c : Cov m)

lemma lvec_skew (x y : Cov m) : bdot (lvec a c x) y + bdot x (lvec a c y) = 0 := by
  simp only [lvec, bdot_sub_left, bdot_smul_left, bdot_sub_right, bdot_smul_right,
    bdot_comm x a, bdot_comm x c]; ring

lemma lvec_self (x : Cov m) : bdot x (lvec a c x) = 0 := by
  have h := lvec_skew a c x x
  rw [bdot_comm] at h; linarith

lemma contr_lvar {U : Mat m} (hU : IsSymmM U) (x : Cov m) :
    contr (lvar a c U) x = lvec a c (contr U x) - contr U (lvec a c x) := by
  have r1 : bdot (contr U c) x = bdot c (contr U x) := by rw [bdot_comm, bdot_contr_swap hU]
  have r2 : bdot (contr U a) x = bdot a (contr U x) := by rw [bdot_comm, bdot_contr_swap hU]
  simp only [lvar, lvec, contr_sub_left, contr_sym, contr_sub_right, contr_smul_right, r1, r2]
  funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma trb_lvar {U : Mat m} (hU : IsSymmM U) : trb (lvar a c U) = 0 := by
  rw [lvar, trb_sub, trb_sym, trb_sym, bdot_contr_swap hU]; ring

lemma lvar_isSymm (U : Mat m) : IsSymmM (lvar a c U) :=
  isSymm_sub (sym_isSymm _ _) (sym_isSymm _ _)

lemma ipb_lvar {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) :
    ipb (lvar a c U) W + ipb U (lvar a c W) = 0 := by
  simp only [lvar, ipb_sub_left, ipb_sub_right, ipb_sym_left hW, ipb_sym_right hU]
  rw [bdot_comm (contr W c), bdot_comm (contr W a)]; ring

/-- **Infinitesimal Lorentz invariance** of the Hessian symbol:
`(Bᵀn)·∂_ξP_b(n)(U,W) + P_b(n)(δ_BU, W) + P_b(n)(U, δ_BW) = 0`. -/
theorem lorentz_invariance (n : Cov m) {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) :
    dP n (lvec a c n) U W + Pform n (lvar a c U) W + Pform n U (lvar a c W) = 0 := by
  have h0 : bdot n (lvec a c n) = 0 := lvec_self a c n
  have hU1 := lvec_skew a c (contr U n) (contr W n)
  have hU2 := lvec_skew a c n (contr U n)
  have hW2 := lvec_skew a c n (contr W n)
  have hI := ipb_lvar a c hU hW
  simp only [Pform, contr_lvar a c hU, contr_lvar a c hW, trb_lvar a c hU, trb_lvar a c hW, dP,
    bdot_sub_left, bdot_sub_right]
  linear_combination hU1 + (trb U * trb W - ipb U W) * h0 - qb n / 2 * hI
    - trb W / 2 * hU2 - trb U / 2 * hW2

/-- **Lorentz identity (Lemma 30(2))**: for symmetric `U, W`,
`b⁻¹(c,n) (a·∂_ξ P_b)(n)(U,W) − b⁻¹(a,n) (c·∂_ξ P_b)(n)(U,W)` factors bilinearly through `Pop n W`
and `Pop n U` (inducing trilinear membership in `𝒥₂ + 𝒥₃` when `a` is linear in `U₁`). -/
theorem lorentz_identity (n : Cov m) {U W : Mat m} (hU : IsSymmM U) (hW : IsSymmM W) :
    bdot c n * dP n a U W - bdot a n * dP n c U W
      = - frob (lvar a c U) (Pop n W) - frob (lvar a c W) (Pop n U) := by
  have h := lorentz_invariance a c n hU hW
  rw [lvec, dP_sub_dir, dP_smul_dir, dP_smul_dir] at h
  rw [frob_Pop _ _ (lvar_isSymm a c U), frob_Pop _ _ (lvar_isSymm a c W), Pform_symm n W]
  linarith

end lorentz

/-! ### The four relations and the three off-diagonal regions (Lemma offdiag) -/

/-- Trilinearity of a form on two-tensors. -/
structure IsTrilinear (F : Tri m) : Prop where
  add₁ : ∀ U U' V W, F (U + U') V W = F U V W + F U' V W
  smul₁ : ∀ (r : ℝ) U V W, F (r • U) V W = r * F U V W
  add₂ : ∀ U V V' W, F U (V + V') W = F U V W + F U V' W
  smul₂ : ∀ (r : ℝ) U V W, F U (r • V) W = r * F U V W
  add₃ : ∀ U V W W', F U V (W + W') = F U V W + F U V W'
  smul₃ : ∀ (r : ℝ) U V W, F U V (r • W) = r * F U V W

/-- `𝒥₁`: forms factoring through `P_b(e) U₁`. -/
def J₁ (e : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Tri m, IsTrilinear Θ ∧ ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ (Pop e U₁) U₂ U₃
/-- `𝒥₂`: forms factoring through `P_b(n) U₂`. -/
def J₂ (n : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Tri m, IsTrilinear Θ ∧ ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ U₁ (Pop n U₂) U₃
/-- `𝒥₃`: forms factoring through `P_b(n) U₃`. -/
def J₃ (n : Cov m) (F : Tri m) : Prop :=
  ∃ Θ : Tri m, IsTrilinear Θ ∧ ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = Θ U₁ U₂ (Pop n U₃)
/-- `𝒥₄`: forms of the mixed-test shape `X(U₁)·(e·∂_ξP_b)(n)(U₂,U₃)` with `X` linear
(annihilated by `T`, Prop. M21). -/
def J₄ (e n : Cov m) (F : Tri m) : Prop :=
  ∃ X : Mat m →ₗ[ℝ] ℝ, ∀ U₁ U₂ U₃, F U₁ U₂ U₃ = X U₁ * dP n e U₂ U₃

/-- Membership in `𝒥₁ + 𝒥₂ + 𝒥₃ + 𝒥₄` (as forms on symmetric tensors). -/
def InIdeal (e n : Cov m) (Ψ : Tri m) : Prop :=
  ∃ F₁ F₂ F₃ F₄ : Tri m, J₁ e F₁ ∧ J₂ n F₂ ∧ J₃ n F₃ ∧ J₄ e n F₄ ∧
    ∀ U₁ U₂ U₃, IsSymmM U₁ → IsSymmM U₂ → IsSymmM U₃ →
      Ψ U₁ U₂ U₃ = F₁ U₁ U₂ U₃ + F₂ U₁ U₂ U₃ + F₃ U₁ U₂ U₃ + F₄ U₁ U₂ U₃

section ideal

@[simp] lemma frob_add_left (U U' W : Mat m) : frob (U + U') W = frob U W + frob U' W := by
  simp only [frob, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma frob_smul_left (r : ℝ) (U W : Mat m) : frob (r • U) W = r * frob U W := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma frob_add_right (U W W' : Mat m) : frob U (W + W') = frob U W + frob U W' := by
  simp only [frob, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
@[simp] lemma frob_smul_right (r : ℝ) (U W : Mat m) : frob U (r • W) = r * frob U W := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

@[simp] lemma lvar_add_left (a a' c : Cov m) (U : Mat m) :
    lvar (a + a') c U = lvar a c U + lvar a' c U := by
  simp only [lvar, sym_add_left, contr_add_right, sym_add_right]; abel
@[simp] lemma lvar_smul_left (r : ℝ) (a c : Cov m) (U : Mat m) :
    lvar (r • a) c U = r • lvar a c U := by
  simp only [lvar, sym_smul_left, contr_smul_right, sym_smul_right, smul_sub]
@[simp] lemma lvar_add_U (a c : Cov m) (U U' : Mat m) :
    lvar a c (U + U') = lvar a c U + lvar a c U' := by
  simp only [lvar, contr_add_left, sym_add_right]; abel
@[simp] lemma lvar_smul_U (r : ℝ) (a c : Cov m) (U : Mat m) :
    lvar a c (r • U) = r • lvar a c U := by
  simp only [lvar, contr_smul_left, sym_smul_right, smul_sub]

@[simp] lemma Phi_add (ξ : Cov m) (X Y : Mat m) : Phi ξ (X + Y) = Phi ξ X + Phi ξ Y := by
  simp [Phi, smul_add]
@[simp] lemma Phi_smul (ξ : Cov m) (r : ℝ) (X : Mat m) : Phi ξ (r • X) = r • Phi ξ X := by
  simp [Phi, smul_comm r]
@[simp] lemma Yof_add (ξ : Cov m) (U U' : Mat m) : Yof ξ (U + U') = Yof ξ U + Yof ξ U' := by
  funext i; simp only [Yof, contr_add_left, trb_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]; ring
@[simp] lemma Yof_smul (ξ : Cov m) (r : ℝ) (U : Mat m) : Yof ξ (r • U) = r • Yof ξ U := by
  funext i; simp only [Yof, contr_smul_left, trb_smul, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]; ring

/-- The linear functional `U₁ ↦ k · b⁻¹(w(U₁), n)` for a linear vector map `w`. -/
def linFun (k : ℝ) (w : Mat m → Cov m) (hadd : ∀ U U', w (U + U') = w U + w U')
    (hsmul : ∀ (r : ℝ) U, w (r • U) = r • w U) (n : Cov m) : Mat m →ₗ[ℝ] ℝ where
  toFun U := k * bdot (w U) n
  map_add' U U' := by rw [hadd, bdot_add_left]; ring
  map_smul' r U := by rw [hsmul, bdot_smul_left]; simp only [RingHom.id_apply, smul_eq_mul]; ring

/-- Trilinearity of `(U₁, U₂, X) ↦ k · frob (δ_{w(U₁), e} U₂) X`. -/
lemma isTrilinear_frob_lvar (k : ℝ) (w : Mat m → Cov m) (hadd : ∀ U U', w (U + U') = w U + w U')
    (hsmul : ∀ (r : ℝ) U, w (r • U) = r • w U) (e : Cov m) :
    IsTrilinear (fun U₁ U₂ X => k * frob (lvar (w U₁) e U₂) X) where
  add₁ U U' V W := by simp only [hadd, lvar_add_left, frob_add_left]; ring
  smul₁ r U V W := by simp only [hsmul, lvar_smul_left, frob_smul_left]; ring
  add₂ U V V' W := by simp only [lvar_add_U, frob_add_left]; ring
  smul₂ r U V W := by simp only [lvar_smul_U, frob_smul_left]; ring
  add₃ U V W W' := by simp only [frob_add_right]; ring
  smul₃ r U V W := by simp only [frob_smul_right]; ring

lemma contrn_add (n : Cov m) (U U' : Mat m) : contr (U + U') n = contr U n + contr U' n :=
  contr_add_left U U' n
lemma contrn_smul (n : Cov m) (r : ℝ) (U : Mat m) : contr (r • U) n = r • contr U n :=
  contr_smul_left r U n

/-- **Region (i)** `b⁻¹(e, n) ≠ 0`: the Lorentz identity with `a = v, c = e` divided by
`b⁻¹(e, n)` lands `Ψ` in `𝒥₂ + 𝒥₃ + 𝒥₄`. -/
theorem psi_mem_ideal_of_bdot_ne_zero (e n : Cov m) (σ : ℝ) (he : bdot e n ≠ 0) :
    InIdeal e n (PsiRed n σ) := by
  set k := σ * (-(1 / 2)) with hk
  refine ⟨0, fun U₁ U₂ U₃ => (-(k / bdot e n)) * frob (lvar (contr U₁ n) e U₃) (Pop n U₂),
    fun U₁ U₂ U₃ => (-(k / bdot e n)) * frob (lvar (contr U₁ n) e U₂) (Pop n U₃),
    fun U₁ U₂ U₃ => linFun (k / bdot e n) (fun U => contr U n) (contrn_add n) (contrn_smul n) n U₁
      * dP n e U₂ U₃, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ => rfl⟩ <;> intros <;> simp
  · refine ⟨fun U₁ X U₃ => (-(k / bdot e n)) * frob (lvar (contr U₁ n) e U₃) X, ?_,
      fun _ _ _ => rfl⟩
    have h := isTrilinear_frob_lvar (-(k / bdot e n)) (fun U => contr U n) (contrn_add n)
      (contrn_smul n) e
    exact ⟨fun U U' V W => h.add₁ U U' W V, fun r U V W => h.smul₁ r U W V,
      fun U V V' W => h.add₃ U W V V', fun r U V W => h.smul₃ r U W V,
      fun U V W W' => h.add₂ U W W' V, fun r U V W => h.smul₂ r U W V⟩
  · exact ⟨_, isTrilinear_frob_lvar (-(k / bdot e n)) (fun U => contr U n) (contrn_add n)
      (contrn_smul n) e, fun _ _ _ => rfl⟩
  · exact ⟨_, fun _ _ _ => rfl⟩
  · intro U₁ U₂ U₃ _ h₂ h₃
    have hL := lorentz_identity (contr U₁ n) e n h₂ h₃
    simp only [PsiRed, linFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_add]
    rw [← hk]
    field_simp
    linear_combination k * hL

/-- **Region (ii)** `q_b(n) ≠ 0`: `ker P_b(n) = 𝒢_n` has constant rank; replacing the high slots by
their gauge parts modulo `𝒥₂ + 𝒥₃`, the differentiated gauge identity kills the rest. -/
theorem psi_mem_ideal_of_qn_ne_zero (hm : (m : ℝ) ≠ 2) (e n : Cov m) (σ : ℝ) (hq : qb n ≠ 0) :
    InIdeal e n (PsiRed n σ) := by
  set k := σ * (-(1 / 2)) with hk
  refine ⟨0, fun U₁ U₂ U₃ => k * dP n (contr U₁ n) (Phi n (Pop n U₂)) U₃,
    fun U₁ U₂ U₃ => k * dP n (contr U₁ n) (sym n (Yof n U₂)) (Phi n (Pop n U₃)), 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ => rfl⟩ <;> intros <;> simp
  · refine ⟨fun U₁ X U₃ => k * dP n (contr U₁ n) (Phi n X) U₃, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun _ _ _ => rfl⟩ <;> intros <;> simp <;> ring
  · refine ⟨fun U₁ U₂ X => k * dP n (contr U₁ n) (sym n (Yof n U₂)) (Phi n X),
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ => rfl⟩ <;> intros <;> simp <;> ring
  · exact ⟨0, fun _ _ _ => by simp⟩
  · intro U₁ U₂ U₃ _ _ _
    have hzero : dP n (contr U₁ n) (sym n (Yof n U₂)) (sym n (Yof n U₃)) = 0 := by
      have h := dP_gauge n (contr U₁ n) (Yof n U₂) (sym_isSymm n (Yof n U₃))
      rw [Pform_gauge_right n (Yof n U₃) (sym_isSymm _ _), add_zero] at h
      exact h
    have e2 := decomp_offcone hm hq U₂
    have e3 := decomp_offcone hm hq U₃
    simp only [PsiRed, Pi.zero_apply, zero_add, add_zero]
    conv_lhs => rw [e2, dP_add_left, e3, dP_add_right, hzero]
    rw [← hk, ← e3]; ring

/-- **Region (iii)** `q_b(e) ≠ 0`: project slot 1 to `e ⊙ Y` modulo `𝒥₁`; then
`v = b⁻¹(Y,n) e + b⁻¹(e,n) Y` and the Lorentz identity with `a = Y, c = e` converts the second term
without dividing by `b⁻¹(e, n)`. -/
theorem psi_mem_ideal_of_qe_ne_zero (hm : (m : ℝ) ≠ 2) (e n : Cov m) (σ : ℝ) (hq : qb e ≠ 0) :
    InIdeal e n (PsiRed n σ) := by
  set k := σ * (-(1 / 2)) with hk
  have hYadd : ∀ U U' : Mat m, Yof e (U + U') = Yof e U + Yof e U' := Yof_add e
  have hYsmul : ∀ (r : ℝ) (U : Mat m), Yof e (r • U) = r • Yof e U := Yof_smul e
  refine ⟨fun U₁ U₂ U₃ => k * dP n (contr (Phi e (Pop e U₁)) n) U₂ U₃,
    fun U₁ U₂ U₃ => (-k) * frob (lvar (Yof e U₁) e U₃) (Pop n U₂),
    fun U₁ U₂ U₃ => (-k) * frob (lvar (Yof e U₁) e U₂) (Pop n U₃),
    fun U₁ U₂ U₃ => linFun (2 * k) (Yof e) hYadd hYsmul n U₁ * dP n e U₂ U₃, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun X U₂ U₃ => k * dP n (contr (Phi e X) n) U₂ U₃, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun _ _ _ => rfl⟩ <;> intros <;> simp <;> ring
  · refine ⟨fun U₁ X U₃ => (-k) * frob (lvar (Yof e U₁) e U₃) X, ?_, fun _ _ _ => rfl⟩
    have h := isTrilinear_frob_lvar (-k) (Yof e) hYadd hYsmul e
    exact ⟨fun U U' V W => h.add₁ U U' W V, fun r U V W => h.smul₁ r U W V,
      fun U V V' W => h.add₃ U W V V', fun r U V W => h.smul₃ r U W V,
      fun U V W W' => h.add₂ U W W' V, fun r U V W => h.smul₂ r U W V⟩
  · exact ⟨_, isTrilinear_frob_lvar (-k) (Yof e) hYadd hYsmul e, fun _ _ _ => rfl⟩
  · exact ⟨_, fun _ _ _ => rfl⟩
  · intro U₁ U₂ U₃ _ h₂ h₃
    have e1 := decomp_offcone hm hq U₁
    have hL := lorentz_identity (Yof e U₁) e n h₂ h₃
    have hv : contr (sym e (Yof e U₁)) n = bdot e n • Yof e U₁ + bdot (Yof e U₁) n • e :=
      contr_sym e (Yof e U₁) n
    simp only [PsiRed, linFun, LinearMap.coe_mk, AddHom.coe_mk]
    conv_lhs => rw [e1, contr_add_left, dP_add_dir, hv, dP_add_dir, dP_smul_dir, dP_smul_dir]
    rw [← hk]
    linear_combination k * hL

/-- **Pairings annihilating `𝒥₁, …, 𝒥₄` vanish on the ideal.** -/
theorem pairing_vanishes {e n : Cov m} (T : Tri m →ₗ[ℝ] ℝ)
    (hT : ∀ F G : Tri m, (∀ U₁ U₂ U₃, IsSymmM U₁ → IsSymmM U₂ → IsSymmM U₃ →
      F U₁ U₂ U₃ = G U₁ U₂ U₃) → T F = T G)
    (h₁ : ∀ F, J₁ e F → T F = 0) (h₂ : ∀ F, J₂ n F → T F = 0) (h₃ : ∀ F, J₃ n F → T F = 0)
    (h₄ : ∀ F, J₄ e n F → T F = 0) {Ψ : Tri m} (hΨ : InIdeal e n Ψ) : T Ψ = 0 := by
  obtain ⟨F₁, F₂, F₃, F₄, j₁, j₂, j₃, j₄, hsum⟩ := hΨ
  have : T Ψ = T (F₁ + F₂ + F₃ + F₄) := hT _ _ fun U₁ U₂ U₃ a b c => by
    simp only [Pi.add_apply]; exact hsum U₁ U₂ U₃ a b c
  rw [this, map_add, map_add, map_add, h₁ _ j₁, h₂ _ j₂, h₃ _ j₃, h₄ _ j₄]; ring

/-- **Off-diagonal localisation (Lemma offdiag)**: on each open region `b⁻¹(e,n) ≠ 0`,
`q_b(n) ≠ 0` or `q_b(e) ≠ 0`, every pairing annihilating the four relations annihilates `Ψ`. -/
theorem offdiag_vanishes (hm : (m : ℝ) ≠ 2) {e n : Cov m} (σ : ℝ)
    (hreg : bdot e n ≠ 0 ∨ qb n ≠ 0 ∨ qb e ≠ 0) (T : Tri m →ₗ[ℝ] ℝ)
    (hT : ∀ F G : Tri m, (∀ U₁ U₂ U₃, IsSymmM U₁ → IsSymmM U₂ → IsSymmM U₃ →
      F U₁ U₂ U₃ = G U₁ U₂ U₃) → T F = T G)
    (h₁ : ∀ F, J₁ e F → T F = 0) (h₂ : ∀ F, J₂ n F → T F = 0) (h₃ : ∀ F, J₃ n F → T F = 0)
    (h₄ : ∀ F, J₄ e n F → T F = 0) : T (PsiRed n σ) = 0 := by
  refine pairing_vanishes T hT h₁ h₂ h₃ h₄ ?_
  rcases hreg with h | h | h
  · exact psi_mem_ideal_of_bdot_ne_zero e n σ h
  · exact psi_mem_ideal_of_qn_ne_zero hm e n σ h
  · exact psi_mem_ideal_of_qe_ne_zero hm e n σ h

end ideal

end VacuumTransport

end
