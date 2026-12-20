module

public import VacuumTransport.GeneralLorentzian

/-!
# The `ΓΓ` density on derivative arrays, the Palatini identity and smooth Lemma 31

* **Full rank-`k` polarization** (`Qdens`, `Qpol`, `Qdens_add`, `Qdens_rankOne_cross`): the
  first-derivative Einstein density `Q_b(X) = j b^{ab}(Γ^c_{ad}Γ^d_{bc} − Γ^c_{ab}Γ^d_{cd})` of an
  arbitrary derivative array `X : Fin m → Mat m` (`∂_α g_cd ↦ X_α cd`) is a quadratic form with
  polarization `Qpol`, and on rank-one arrays `X_α = ξ_α U`, `Y_α = ζ_α W` with `U, W` symmetric,
  `Q_b(X + Y) − Q_b(X) − Q_b(Y) = Bform_b(ξ, U; ζ, W)`, including `ξ ≠ ζ`.
* **The Palatini / Einstein–Hilbert identity at the level of 2-jets** (`palatini_jet`): for a
  symmetric inverse metric `G`, symmetric first derivatives `dg c = ∂_c g` and symmetric second
  derivatives `ddg c d = ∂_c∂_d g`, with `∂_e G = −G (∂_e g) G` and `∂_a j = ½ j tr(G ∂_a g)`,
  `j g^{bc} Ric_{bc} = j g^{ab}(Γ^c_{ad}Γ^d_{bc} − Γ^c_{ab}Γ^d_{cd}) + ∂_a(j W^a)`,
  `W^a = g^{bc}Γ^a_{bc} − g^{ab}Γ^c_{bc}`.
* **Smooth-coefficient Lemma 31** (`offdiag_smooth_covariance_ideal`): on each of the three
  regions `{b⁻¹(e,n) ≠ 0}`, `{q_b(n) ≠ 0}`, `{q_b(e) ≠ 0}`, explicit coefficients
  `Θ₁, Θ₂, Θ₃, X` (rational in `(e, n)`, trilinear resp. linear in the arrays) with
  `α d_bP_b(n)[U₁](U₂,U₃) + β (U₁n♯·∂_ξP_b)(n)(U₂,U₃)
     = Θ₁(P_b(e)U₁, U₂, U₃) + Θ₂(U₁, P_b(n)U₂, U₃) + Θ₃(U₁, U₂, P_b(n)U₃) + X(U₁)(e·∂_ξP_b)(n)(U₂,U₃)`
  for symmetric arrays, and each coefficient is `ContDiffOn ℝ ∞` in `(e, n)` on its open region.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Matrix
open scoped ContDiff

namespace VacuumTransport

/-! ### The `ΓΓ` density of a derivative array -/

section Arrays

variable {m : ℕ}

/-- Derivative arrays `X α = ∂_α g` (one covariant two-tensor for each derivative index). -/
abbrev Arr (m : ℕ) := Fin m → Mat m

/-- The Christoffel symbol of an array, `Γ^c_{ad}(X) = ½ G^{ce}(X_{a,ed} + X_{d,ea} − X_{e,ad})`. -/
def ChrA (G : Mat m) (X : Arr m) (c a d : Fin m) : ℝ :=
  ∑ e, G c e * (X a e d + X d e a - X e a d) / 2

/-- The bilinear `ΓΓ` form `Σ G^{ab}(Γ^c_{ad}(X)Γ^d_{bc}(Y) − Γ^c_{ab}(X)Γ^d_{cd}(Y))`. -/
def Q2 (G : Mat m) (X Y : Arr m) : ℝ :=
  ∑ a, ∑ b, G a b * ((∑ c, ∑ d, ChrA G X c a d * ChrA G Y d b c)
    - ∑ c, ChrA G X c a b * ∑ d, ChrA G Y d c d)

/-- **The first-derivative Einstein density** of an arbitrary derivative array,
`Q(X) = j G^{ab}(Γ^c_{ad}Γ^d_{bc} − Γ^c_{ab}Γ^d_{cd})`. -/
def Qdens (G : Mat m) (j : ℝ) (X : Arr m) : ℝ := j * Q2 G X X

/-- The polarization of `Qdens`. -/
def Qpol (G : Mat m) (j : ℝ) (X Y : Arr m) : ℝ := j * (Q2 G X Y + Q2 G Y X)

/-- The rank-one array `X_α = ξ_α U` (the substitution `∂_α g ↦ ξ_α U`). -/
def rankOne (ξ : Cov m) (U : Mat m) : Arr m := fun α => ξ α • U

lemma ChrA_add (G : Mat m) (X Y : Arr m) (c a d : Fin m) :
    ChrA G (X + Y) c a d = ChrA G X c a d + ChrA G Y c a d := by
  simp only [ChrA, Pi.add_apply, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma Q2_add_left (G : Mat m) (X X' Y : Arr m) : Q2 G (X + X') Y = Q2 G X Y + Q2 G X' Y := by
  simp only [Q2, ChrA_add, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [add_mul, sum_add_distrib]
  ring

lemma Q2_add_right (G : Mat m) (X Y Y' : Arr m) : Q2 G X (Y + Y') = Q2 G X Y + Q2 G X Y' := by
  simp only [Q2, ChrA_add, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [mul_add, sum_add_distrib]
  ring

/-- **`Qdens` is a quadratic form with polarization `Qpol`**. -/
theorem Qdens_add (G : Mat m) (j : ℝ) (X Y : Arr m) :
    Qdens G j (X + Y) = Qdens G j X + Qdens G j Y + Qpol G j X Y := by
  simp only [Qdens, Qpol, Q2_add_left, Q2_add_right]
  ring

lemma ChrA_rankOne (G : Mat m) (ξ : Cov m) (U : Mat m) (c a d : Fin m) :
    ChrA G (rankOne ξ U) c a d = ChrI G ξ U c a d := by
  simp only [ChrA, ChrI, rankOne, Matrix.smul_apply, smul_eq_mul]

lemma Q2_rankOne (G : Mat m) (ξ ζ : Cov m) (U W : Mat m) :
    Q2 G (rankOne ξ U) (rankOne ζ W) = F1I G ξ U ζ W - F2I G ξ U ζ W := by
  simp only [Q2, F1I, F2I, ChrA_rankOne, mul_sub, sum_sub_distrib]

/-- On rank-one arrays the density is the frozen density `ggDensityI`. -/
theorem Qdens_rankOne (G : Mat m) (j : ℝ) (ξ : Cov m) (U : Mat m) :
    Qdens G j (rankOne ξ U) = ggDensityI G j ξ U := by
  simp only [Qdens, Q2, ggDensityI, ChrA_rankOne]

/-- **Full `ΓΓ` cross-polarization** for an arbitrary symmetric inverse metric:
`Q(ξ ⊗ U + ζ ⊗ W) − Q(ξ ⊗ U) − Q(ζ ⊗ W) = C^{αβ}_{AB} ξ_α ζ_β U_A W_B`, for all `ξ, ζ`. -/
theorem Qdens_rankOne_crossI {G : Mat m} (hG : SymM G) (j : ℝ) (ξ ζ : Cov m) {U W : Mat m}
    (hU : SymM U) (hW : SymM W) :
    Qdens G j (rankOne ξ U + rankOne ζ W) - Qdens G j (rankOne ξ U) - Qdens G j (rankOne ζ W)
      = BformI G j ξ U ζ W := by
  rw [Qdens_add, ← ggPolI_eq_BformI j ξ ζ hG hU hW, Qpol, Q2_rankOne, Q2_rankOne, ggPolI]
  ring

/-- **Full `ΓΓ` cross-polarization for every constant Lorentzian `b`**:
`Q_b(X + Y) − Q_b(X) − Q_b(Y) = Bform_b(ξ, U; ζ, W)` for `X = ξ ⊗ U`, `Y = ζ ⊗ W`. -/
theorem Qdens_rankOne_cross [NeZero m] (b : LorentzMetric m) (ξ ζ : Cov m) {U W : Mat m}
    (hU : IsSymmM U) (hW : IsSymmM W) :
    Qdens b.inv b.jb (rankOne ξ U + rankOne ζ W) - Qdens b.inv b.jb (rankOne ξ U)
      - Qdens b.inv b.jb (rankOne ζ W) = Bform_g b ξ U ζ W :=
  Qdens_rankOne_crossI b.inv_symM b.jb ξ ζ hU hW

/-- On the diagonal `ξ = ζ`, `U = W` the density is `½ P_b(ξ)(U, U)`. -/
theorem Qdens_rankOne_eq_half_Pform [NeZero m] (b : LorentzMetric m) (ξ : Cov m) {U : Mat m}
    (hU : IsSymmM U) : Qdens b.inv b.jb (rankOne ξ U) = Pform_g b ξ U U / 2 := by
  rw [Qdens_rankOne, ggDensityI_eq_half_PformI b.jb ξ b.inv_symM hU, Pform_g]

end Arrays

/-! ### The Palatini identity at the level of 2-jets -/

section Palatini

variable {m : ℕ} (G : Mat m) (j : ℝ) (dg : Arr m) (ddg : Fin m → Arr m)

/-- `∂_e g^{ab} = −(G (∂_e g) G)^{ab}` (derivative of the inverse metric). -/
def dInvJ (e a b : Fin m) : ℝ := -∑ c, ∑ d, G a c * dg e c d * G d b

/-- `∂_e Γ^a_{bc}` for the 2-jet `(G, dg, ddg)`. -/
def dChrJ (e a b c : Fin m) : ℝ :=
  ∑ d, dInvJ G dg e a d * (dg b d c + dg c d b - dg d b c) / 2
    + ∑ d, G a d * (ddg e b d c + ddg e c d b - ddg e d b c) / 2

/-- The Ricci tensor of the 2-jet,
`R_{bc} = ∂_aΓ^a_{bc} − ∂_cΓ^a_{ab} + Γ^a_{ad}Γ^d_{bc} − Γ^a_{cd}Γ^d_{ab}`. -/
def RicJ (b c : Fin m) : ℝ :=
  ∑ a, dChrJ G dg ddg a a b c - ∑ a, dChrJ G dg ddg c a a b
    + ∑ a, ∑ d, ChrA G dg a a d * ChrA G dg d b c - ∑ a, ∑ d, ChrA G dg a c d * ChrA G dg d a b

/-- The Einstein–Hilbert density `j g^{bc} R_{bc}` of the 2-jet. -/
def scalDensJ : ℝ := j * ∑ b, ∑ c, G b c * RicJ G dg ddg b c

/-- `W^a = g^{bc}Γ^a_{bc} − g^{ab}Γ^c_{bc}`. -/
def WJ (a : Fin m) : ℝ :=
  ∑ b, ∑ c, G b c * ChrA G dg a b c - ∑ b, G a b * ∑ c, ChrA G dg c b c

/-- `∂_e W^a` (product rule). -/
def dWJ (e a : Fin m) : ℝ :=
  ∑ b, ∑ c, (dInvJ G dg e b c * ChrA G dg a b c + G b c * dChrJ G dg ddg e a b c)
    - ∑ b, (dInvJ G dg e a b * ∑ c, ChrA G dg c b c + G a b * ∑ c, dChrJ G dg ddg e c b c)

/-- `∂_e j = ½ j tr(G ∂_e g)` (Jacobi's formula). -/
def djJ (e : Fin m) : ℝ := j / 2 * ∑ c, ∑ d, G c d * dg e c d

/-- The total divergence `∂_a(j W^a)`. -/
def divJ : ℝ := ∑ a, (djJ G j dg a * WJ G dg a + j * dWJ G dg ddg a a)

/-! #### Index lemmas -/

variable {G dg ddg}

/-- `Γ^a_{bc} = Γ^a_{cb}`. -/
lemma ChrA_symm (hdg : ∀ c, SymM (dg c)) (a b c : Fin m) : ChrA G dg a b c = ChrA G dg a c b := by
  simp only [ChrA]
  refine sum_congr rfl fun e _ => ?_
  rw [hdg e b c]; ring

/-- `∂_eΓ^a_{bc} = ∂_eΓ^a_{cb}`. -/
lemma dChrJ_symm (hdg : ∀ c, SymM (dg c)) (hddg : ∀ e c, SymM (ddg e c)) (e a b c : Fin m) :
    dChrJ G dg ddg e a b c = dChrJ G dg ddg e a c b := by
  simp only [dChrJ]
  congr 1
  · refine sum_congr rfl fun d _ => ?_; rw [hdg d b c]; ring
  · refine sum_congr rfl fun d _ => ?_; rw [hddg e d b c]; ring

/-- The trace `τ_a = Γ^d_{da}`. -/
def trChr (G : Mat m) (dg : Arr m) (a : Fin m) : ℝ := ∑ d, ChrA G dg d d a

/-- `Γ^d_{da} = ½ g^{cd} ∂_a g_{cd}`. -/
lemma trChr_eq (hG : SymM G) (hdg : ∀ c, SymM (dg c)) (a : Fin m) :
    trChr G dg a = (1 / 2) * ∑ c, ∑ d, G c d * dg a c d := by
  have h1 : ∑ d, ∑ e, G d e * dg d e a = ∑ d, ∑ e, G d e * dg e d a := by
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by rw [hG e d]
  have h2 : ∑ d, ∑ e, G d e * dg a e d = ∑ c, ∑ d, G c d * dg a c d :=
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => by rw [hdg a d c]
  simp only [trChr, ChrA]
  rw [← h2]
  have h3 : ∑ d, ∑ e, G d e * (dg d e a + dg a e d - dg e d a) / 2
      = (1 / 2) * ((∑ d, ∑ e, G d e * dg d e a) + (∑ d, ∑ e, G d e * dg a e d)
        - ∑ d, ∑ e, G d e * dg e d a) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring
  rw [h3, h1]; ring

lemma djJ_eq (hG : SymM G) (hdg : ∀ c, SymM (dg c)) (a : Fin m) :
    djJ G j dg a = j * trChr G dg a := by
  rw [djJ, trChr_eq hG hdg]; ring

/-- `∂_e g^{bc} = −g^{bd}Γ^c_{ed} − g^{cd}Γ^b_{ed}`. -/
lemma dInvJ_eq (hG : SymM G) (hdg : ∀ c, SymM (dg c)) (e b c : Fin m) :
    dInvJ G dg e b c = -∑ d, (G b d * ChrA G dg c e d + G c d * ChrA G dg b e d) := by
  have hswap : ∑ d, G c d * ChrA G dg b e d
      = ∑ d, ∑ f, G b d * (G c f * (dg e d f + dg f d e - dg d e f) / 2) := by
    simp only [ChrA, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun f _ => by ring
  have hfirst : ∑ d, G b d * ChrA G dg c e d
      = ∑ d, ∑ f, G b d * (G c f * (dg e f d + dg d f e - dg f e d) / 2) := by
    simp only [ChrA, mul_sum]
  rw [dInvJ, neg_inj, sum_add_distrib, hfirst, hswap, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [hG f c, hdg e f d, hdg d f e, hdg f e d]
  ring

/-! #### Named contractions -/

/-- `Q = g^{xy}Γ^p_{xq}Γ^q_{yp}`. -/
def Qx (G : Mat m) (dg : Arr m) : ℝ :=
  ∑ x, ∑ y, ∑ p, ∑ q, G x y * (ChrA G dg p x q * ChrA G dg q y p)

/-- `τ_a g^{bc}Γ^a_{bc}`. -/
def Tw (G : Mat m) (dg : Arr m) : ℝ :=
  ∑ a, trChr G dg a * ∑ b, ∑ c, G b c * ChrA G dg a b c

/-- `g^{ab}τ_aτ_b`. -/
def Tt (G : Mat m) (dg : Arr m) : ℝ := ∑ a, ∑ b, G a b * (trChr G dg a * trChr G dg b)

/-- `g^{ab}Γ^c_{ab}τ_c`. -/
def Tg (G : Mat m) (dg : Arr m) : ℝ := ∑ a, ∑ b, G a b * ∑ c, ChrA G dg c a b * trChr G dg c

/-- `g^{bc}∂_aΓ^a_{bc}`. -/
def DA (G : Mat m) (dg : Arr m) (ddg : Fin m → Arr m) : ℝ :=
  ∑ a, ∑ b, ∑ c, G b c * dChrJ G dg ddg a a b c

/-- `g^{ab}∂_aΓ^c_{bc}`. -/
def DB (G : Mat m) (dg : Arr m) (ddg : Fin m → Arr m) : ℝ :=
  ∑ a, ∑ b, G a b * ∑ c, dChrJ G dg ddg a c b c

lemma sum_ChrA_trace (hdg : ∀ c, SymM (dg c)) (b : Fin m) :
    ∑ c, ChrA G dg c b c = trChr G dg b :=
  sum_congr rfl fun c _ => ChrA_symm hdg c b c

/-- **The scalar density in named contractions**. -/
lemma scalDensJ_eq (hG : SymM G) (hdg : ∀ c, SymM (dg c)) (hddg : ∀ e c, SymM (ddg e c)) :
    scalDensJ G j dg ddg = j * (DA G dg ddg - DB G dg ddg + Tw G dg - Qx G dg) := by
  have hDA : ∑ b, ∑ c, G b c * ∑ a, dChrJ G dg ddg a a b c = DA G dg ddg := by
    simp only [DA, mul_sum]
    exact (sum_congr rfl fun b _ => sum_comm).trans sum_comm
  have hDB : ∑ b, ∑ c, G b c * ∑ a, dChrJ G dg ddg c a a b = DB G dg ddg := by
    simp only [DB, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [hG b c, dChrJ_symm hdg hddg c a a b]
  have hTw : ∑ b, ∑ c, G b c * ∑ a, ∑ d, ChrA G dg a a d * ChrA G dg d b c = Tw G dg := by
    have : ∀ b c, ∑ a, ∑ d, ChrA G dg a a d * ChrA G dg d b c
        = ∑ d, trChr G dg d * ChrA G dg d b c := fun b c => by
      rw [sum_comm]; simp only [trChr, sum_mul]
    simp only [this, Tw, mul_sum]
    refine (sum_congr rfl fun b _ => sum_comm).trans (sum_comm.trans ?_)
    exact sum_congr rfl fun d _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  have hQ : ∑ b, ∑ c, G b c * ∑ a, ∑ d, ChrA G dg a c d * ChrA G dg d a b = Qx G dg := by
    simp only [Qx, mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun a _ => by
      rw [ChrA_symm hdg d a b]; ring
  simp only [scalDensJ, RicJ, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [hDA, hDB, hTw, hQ]

/-- **The `ΓΓ` density in named contractions**. -/
lemma Qdens_eq (hdg : ∀ c, SymM (dg c)) : Qdens G j dg = j * (Qx G dg - Tg G dg) := by
  simp only [Qdens, Q2, mul_sub, sum_sub_distrib, sum_ChrA_trace hdg]
  congr 2
  simp only [Qx, mul_sum]

/-- **The divergence in named contractions**. -/
lemma divJ_eq (hG : SymM G) (hdg : ∀ c, SymM (dg c)) :
    divJ G j dg ddg = j * (Tw G dg - 2 * Qx G dg + Tg G dg + DA G dg ddg - DB G dg ddg) := by
  have h7a : ∑ a, ∑ b, ∑ c, ∑ d, G b d * ChrA G dg c a d * ChrA G dg a b c = Qx G dg := by
    simp only [Qx]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have : ∀ a, ∑ c, ∑ d, G b d * ChrA G dg c a d * ChrA G dg a b c
        = ∑ d, ∑ c, G b d * (ChrA G dg a b c * ChrA G dg c d a) := fun a => by
      rw [sum_comm]
      exact sum_congr rfl fun d _ => sum_congr rfl fun c _ => by rw [ChrA_symm hdg c a d]; ring
    simp only [this]
    rw [sum_comm]
  have h7b : ∑ a, ∑ b, ∑ c, ∑ d, G c d * ChrA G dg b a d * ChrA G dg a b c = Qx G dg := by
    rw [sum_block_swap]
    simp only [Qx]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun a _ =>
      sum_congr rfl fun b _ => ?_
    rw [ChrA_symm hdg b a d, ChrA_symm hdg a b c]; ring
  have h7 : ∑ a, ∑ b, ∑ c, dInvJ G dg a b c * ChrA G dg a b c = -2 * Qx G dg := by
    have hsplit : ∑ a, ∑ b, ∑ c, dInvJ G dg a b c * ChrA G dg a b c
        = -((∑ a, ∑ b, ∑ c, ∑ d, G b d * ChrA G dg c a d * ChrA G dg a b c)
          + ∑ a, ∑ b, ∑ c, ∑ d, G c d * ChrA G dg b a d * ChrA G dg a b c) := by
      simp only [dInvJ_eq hG hdg, neg_mul, sum_mul, add_mul, sum_add_distrib, sum_neg_distrib]
    rw [hsplit, h7a, h7b]
    ring
  have h8 : -∑ a, ∑ b, dInvJ G dg a a b * trChr G dg b = Tg G dg + Tt G dg := by
    simp only [dInvJ_eq hG hdg, neg_mul, sum_mul, add_mul, sum_add_distrib, sum_neg_distrib,
      neg_neg]
    congr 1
    · simp only [Tg, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun d _ => sum_congr rfl fun b _ => by ring
    · simp only [Tt]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      simp only [trChr, ← sum_mul, ← mul_sum]
      ring
  have hW : ∑ a, trChr G dg a * WJ G dg a = Tw G dg - Tt G dg := by
    simp only [WJ, Tw, Tt, mul_sub, sum_sub_distrib, sum_ChrA_trace hdg, mul_sum]
    congr 1
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hdW : ∑ a, dWJ G dg ddg a a = -2 * Qx G dg + DA G dg ddg + Tg G dg + Tt G dg
      - DB G dg ddg := by
    simp only [dWJ, sum_add_distrib, sum_sub_distrib, sum_ChrA_trace hdg]
    rw [h7]
    have h8' := h8
    rw [neg_eq_iff_eq_neg] at h8'
    rw [h8']
    simp only [DA, DB]
    ring
  simp only [divJ, djJ_eq j hG hdg, sum_add_distrib, mul_assoc, ← mul_sum, hW, hdW]
  ring

/-- **The Einstein–Hilbert / Palatini identity** at the level of 2-jets: for a symmetric inverse
metric `G`, symmetric first derivatives `∂_c g` and symmetric second derivatives `∂_e∂_c g`,
`j g^{bc} R_{bc} = j g^{ab}(Γ^c_{ad}Γ^d_{bc} − Γ^c_{ab}Γ^d_{cd}) + ∂_a(j W^a)`. -/
theorem palatini_jet (hG : SymM G) (hdg : ∀ c, SymM (dg c)) (hddg : ∀ e c, SymM (ddg e c)) :
    scalDensJ G j dg ddg = Qdens G j dg + divJ G j dg ddg := by
  rw [scalDensJ_eq j hG hdg hddg, Qdens_eq j hdg, divJ_eq j hG hdg]
  ring

end Palatini

/-! ### Calculus along paths: the inverse and the density -/

section PathCalculus

open Filter Topology

variable {m : ℕ}

/-- A matrix as a plain array `Fin m → Fin m → ℝ` (so that the normed-space structure of the pi
type applies). -/
def toArr (M : Mat m) : Fin m → Fin m → ℝ := fun a b => M a b

/-- `det` on arrays. -/
def detArr (M : Fin m → Fin m → ℝ) : ℝ := (Matrix.of M).det

lemma detArr_toArr (M : Mat m) : detArr (toArr M) = M.det := rfl

lemma differentiable_detArr : Differentiable ℝ (detArr (m := m)) := by
  have h : (detArr (m := m)) = fun M => ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i := by
    funext M
    simp only [detArr, Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [h]; fun_prop

lemma hasDerivAt_arr_of_hasMatDeriv {A : ℝ → Mat m} {A' : Mat m} (hA : HasMatDeriv A A') :
    HasDerivAt (fun t => toArr (A t)) (toArr A') 0 := by
  rw [hasDerivAt_pi]; intro a; rw [hasDerivAt_pi]; intro c; exact hA a c

/-- **Jacobi's formula along a path**: `d/dt det A(t)|₀ = det A(0) tr(A(0)⁻¹ A'(0))`. -/
theorem hasDerivAt_det_path {A : ℝ → Mat m} {A' : Mat m} (hA : HasMatDeriv A A')
    (h0 : IsUnit (A 0).det) :
    HasDerivAt (fun t => (A t).det) ((A 0).det * ((A 0)⁻¹ * A').trace) 0 := by
  have hD := (differentiable_detArr (toArr (A 0))).hasFDerivAt
  have h1 := hD.comp_hasDerivAt (0 : ℝ) (hasDerivAt_arr_of_hasMatDeriv hA)
  have hline := hasDerivAt_arr_of_hasMatDeriv (hasMatDeriv_line (A 0) A')
  have hD' : HasFDerivAt detArr (fderiv ℝ detArr (toArr (A 0)))
      ((fun t : ℝ => toArr (A 0 + t • A')) 0) := by simpa using hD
  have h2 := hD'.comp_hasDerivAt (0 : ℝ) hline
  have h3 := hasDerivAt_det_line h0 A'
  have heq : fderiv ℝ detArr (toArr (A 0)) (toArr A') = (A 0).det * ((A 0)⁻¹ * A').trace :=
    h2.unique h3
  rw [heq] at h1
  exact h1

/-- **Derivative of the inverse along a path**: `d/dt A(t)⁻¹|₀ = −A(0)⁻¹ A'(0) A(0)⁻¹`. -/
theorem hasMatDeriv_inv_path {A : ℝ → Mat m} {A' : Mat m} (hA : HasMatDeriv A A')
    (h0 : (A 0).det ≠ 0) :
    HasMatDeriv (fun t => (A t)⁻¹) (-((A 0)⁻¹ * A' * (A 0)⁻¹)) := by
  have hcont' := (hasDerivAt_arr_of_hasMatDeriv hA).continuousAt
  have hcont : ContinuousAt A 0 := hcont'
  have hdetc : ContinuousAt (fun t => (A t).det) 0 :=
    ContinuousAt.comp (g := detArr) (f := fun t => toArr (A t)) (x := 0)
      (differentiable_detArr.continuous.continuousAt) hcont'
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), (A t).det ≠ 0 := hdetc.eventually_ne h0
  have hinv : ContinuousAt (fun t => (A t)⁻¹) 0 := by
    have h0' : ContinuousAt Ring.inverse (A 0).det := by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h0
    exact (continuousAt_matrix_inv _ h0').comp hcont
  have hslope' : Tendsto (fun t : ℝ => toArr (t⁻¹ • (A t - A 0))) (𝓝[≠] 0) (𝓝 (toArr A')) := by
    rw [tendsto_pi_nhds]; intro d; rw [tendsto_pi_nhds]; intro f
    refine (hasDerivAt_iff_tendsto_slope.1 (hA d f)).congr fun t => ?_
    rw [slope_def_field]
    simp only [toArr, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, sub_zero]
    ring
  have hslope : Tendsto (fun t : ℝ => (t⁻¹ • (A t - A 0) : Mat m)) (𝓝[≠] 0) (𝓝 A') := hslope'
  intro a c
  rw [hasDerivAt_iff_tendsto_slope]
  have hF : Continuous fun X : Mat m × Mat m => -((X.1 * X.2 * (A 0)⁻¹) a c) :=
    (((continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_const).matrix_elem a c).neg
  have hlim : Tendsto (fun t : ℝ => -(((A t)⁻¹ * (t⁻¹ • (A t - A 0)) * (A 0)⁻¹) a c)) (𝓝[≠] 0)
      (𝓝 ((-((A 0)⁻¹ * A' * (A 0)⁻¹)) a c)) := by
    have hpair := (hinv.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hslope
    have := (hF.tendsto ((A 0)⁻¹, A')).comp hpair
    simpa [Function.comp_def] using this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hdet] with t ht hdt
  have hX : (A t)⁻¹ * A t = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdt)
  have hY : A 0 * (A 0)⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h0)
  have e : (A t)⁻¹ * (A t - A 0) * (A 0)⁻¹ = (A 0)⁻¹ - (A t)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hX, Matrix.one_mul, Matrix.mul_assoc, hY,
      Matrix.mul_one]
  rw [slope_def_field, sub_zero, Matrix.mul_smul, Matrix.smul_mul, e]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have ht' : t ≠ 0 := ht
  field_simp
  ring

/-- **Derivative of the density** `√|det A(t)|` along a path. -/
theorem hasDerivAt_sqrt_abs_det_path {A : ℝ → Mat m} {A' : Mat m} (hA : HasMatDeriv A A')
    (h0 : (A 0).det ≠ 0) :
    HasDerivAt (fun t => Real.sqrt |(A t).det|)
      (Real.sqrt |(A 0).det| / 2 * ((A 0)⁻¹ * A').trace) 0 := by
  have hdet := hasDerivAt_det_path hA (isUnit_iff_ne_zero.2 h0)
  have habs := (hasDerivAt_abs h0).comp (0 : ℝ) hdet
  have hsq := habs.sqrt (abs_pos.2 h0).ne'
  refine hsq.congr_deriv ?_
  have hs : 0 < Real.sqrt |(A 0).det| := Real.sqrt_pos.2 (abs_pos.2 h0)
  have hsq2 : Real.sqrt |(A 0).det| * Real.sqrt |(A 0).det| = |(A 0).det| :=
    Real.mul_self_sqrt (abs_nonneg _)
  rw [Function.comp_apply, ← mul_assoc, sign_mul_self, div_eq_iff (by positivity)]
  linear_combination -((A 0)⁻¹ * A').trace * hsq2

end PathCalculus

/-! ### Coordinate Christoffel symbols, Ricci tensor and the Palatini identity -/

section Coordinates

open Filter Topology

variable {m : ℕ}

/-- The coordinate partial derivative `∂_i F(x) = d/dt F(x + t e_i)|₀`. -/
def pdv (i : Fin m) (F : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  deriv (fun t : ℝ => F (x + t • Pi.single i 1)) 0

lemma hasDerivAt_line_of_differentiableAt {F : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hF : DifferentiableAt ℝ F x) (v : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ => F (x + t • v)) (fderiv ℝ F x v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h' : HasFDerivAt F (fderiv ℝ F x) ((fun t : ℝ => x + t • v) 0) := by
    simpa using hF.hasFDerivAt
  exact h'.comp_hasDerivAt (0 : ℝ) hline

lemma pdv_eq_fderiv {F : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hF : DifferentiableAt ℝ F x)
    (i : Fin m) : pdv i F x = fderiv ℝ F x (Pi.single i 1) :=
  (hasDerivAt_line_of_differentiableAt hF _).deriv

lemma differentiable_pdv {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (c : Fin m) :
    Differentiable ℝ (pdv c F) := by
  have e : pdv c F = fun y => fderiv ℝ F y (Pi.single c 1) :=
    funext fun y => pdv_eq_fderiv (hF.differentiable (by norm_num) y) c
  rw [e]
  exact fun y => ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    y).clm_apply (differentiableAt_const _)

variable (g : (Fin m → ℝ) → Mat m)

/-- First coordinate derivatives `(∂_c g)_{ab}`. -/
def dgF (x : Fin m → ℝ) : Arr m := fun c => Matrix.of fun a b => pdv c (fun y => g y a b) x

/-- Second coordinate derivatives `(∂_e∂_c g)_{ab}`. -/
def ddgF (x : Fin m → ℝ) : Fin m → Arr m := fun e c =>
  Matrix.of fun a b => pdv e (fun y => pdv c (fun z => g z a b) y) x

/-- The inverse metric `g^{ab}(x)`. -/
def GF (x : Fin m → ℝ) : Mat m := (g x)⁻¹

/-- The density `j_g(x) = √|det g(x)|`. -/
def jF (x : Fin m → ℝ) : ℝ := Real.sqrt |(g x).det|

/-- **The coordinate Christoffel symbols** `Γ^a_{bc}(g)(x)`. -/
def ChrF (x : Fin m → ℝ) (a b c : Fin m) : ℝ := ChrA (GF g x) (dgF g x) a b c

/-- **The coordinate Ricci tensor**
`R_{bc} = ∂_aΓ^a_{bc} − ∂_cΓ^a_{ab} + Γ^a_{ad}Γ^d_{bc} − Γ^a_{cd}Γ^d_{ab}`. -/
def RicF (x : Fin m → ℝ) (b c : Fin m) : ℝ :=
  ∑ a, pdv a (fun y => ChrF g y a b c) x - ∑ a, pdv c (fun y => ChrF g y a a b) x
    + ∑ a, ∑ d, ChrF g x a a d * ChrF g x d b c - ∑ a, ∑ d, ChrF g x a c d * ChrF g x d a b

/-- The Einstein–Hilbert density `j_g g^{bc} R_{bc}(g)`. -/
def scalDensF (x : Fin m → ℝ) : ℝ := jF g x * ∑ b, ∑ c, GF g x b c * RicF g x b c

/-- The current `j_g W^a`, `W^a = g^{bc}Γ^a_{bc} − g^{ab}Γ^c_{bc}`. -/
def jWF (x : Fin m → ℝ) (a : Fin m) : ℝ := jF g x * WJ (GF g x) (dgF g x) a

/-- The coordinate divergence `∂_a(j_g W^a)`. -/
def divF (x : Fin m → ℝ) : ℝ := ∑ a, pdv a (fun y => jWF g y a) x

/-! #### Derivatives along the coordinate lines -/

section LineDerivatives

variable {g} {x : Fin m → ℝ}

lemma hasDerivAt_g_line (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b) (e a b : Fin m) :
    HasDerivAt (fun t : ℝ => g (x + t • Pi.single e 1) a b) (dgF g x e a b) 0 := by
  have hd := (hC2 a b).differentiable (by norm_num) x
  exact (hasDerivAt_line_of_differentiableAt hd (Pi.single e 1)).congr_deriv
    (pdv_eq_fderiv hd e).symm

lemma hasMatDeriv_g_line (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b) (e : Fin m) :
    HasMatDeriv (fun t : ℝ => g (x + t • Pi.single e 1)) (dgF g x e) :=
  fun a b => hasDerivAt_g_line hC2 e a b

lemma hasMatDeriv_dgF_line (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b) (e c : Fin m) :
    HasMatDeriv (fun t : ℝ => dgF g (x + t • Pi.single e 1) c) (ddgF g x e c) := by
  intro a b
  have hd := differentiable_pdv (hC2 a b) c x
  exact (hasDerivAt_line_of_differentiableAt hd (Pi.single e 1)).congr_deriv
    (pdv_eq_fderiv hd e).symm

lemma hasMatDeriv_GF_line (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b) (hx : (g x).det ≠ 0)
    (e : Fin m) :
    HasMatDeriv (fun t : ℝ => GF g (x + t • Pi.single e 1)) (-(GF g x * dgF g x e * GF g x)) := by
  have h0 : ((fun t : ℝ => g (x + t • Pi.single e 1)) 0).det ≠ 0 := by simpa using hx
  have h := hasMatDeriv_inv_path (hasMatDeriv_g_line hC2 e) h0
  simp only [zero_smul, add_zero] at h
  exact h

lemma dInvJ_eq_mat (G : Mat m) (dg : Arr m) (e a d : Fin m) :
    dInvJ G dg e a d = (-(G * dg e * G)) a d := by
  simp only [dInvJ, Matrix.neg_apply, Matrix.mul_apply, sum_mul]
  rw [sum_comm]

/-- The derivative of `Γ^a_{bc}` along a path of 1-jets. -/
lemma hasDerivAt_ChrA_path {Gp : ℝ → Mat m} {G' : Mat m} {Xp : ℝ → Arr m} {X' : Arr m}
    (hG : HasMatDeriv Gp G') (hX : ∀ c, HasMatDeriv (fun t => Xp t c) (X' c)) (a b c : Fin m) :
    HasDerivAt (fun t => ChrA (Gp t) (Xp t) a b c)
      (∑ e, (G' a e * (Xp 0 b e c + Xp 0 c e b - Xp 0 e b c)
        + Gp 0 a e * (X' b e c + X' c e b - X' e b c)) / 2) 0 := by
  unfold ChrA
  exact HasDerivAt.fun_sum fun e _ =>
    ((hG a e).fun_mul (((hX b e c).add (hX c e b)).sub (hX e b c))).div_const 2

lemma hasDerivAt_ChrF_line (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b) (hx : (g x).det ≠ 0)
    (e a b c : Fin m) :
    HasDerivAt (fun t : ℝ => ChrF g (x + t • Pi.single e 1) a b c)
      (dChrJ (GF g x) (dgF g x) (ddgF g x) e a b c) 0 := by
  have h := hasDerivAt_ChrA_path (hasMatDeriv_GF_line hC2 hx e)
    (fun c => hasMatDeriv_dgF_line (x := x) hC2 e c) a b c
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, dChrJ, dInvJ_eq_mat, ← sum_add_distrib]
  exact sum_congr rfl fun d _ => by ring

lemma hasDerivAt_WJ_line (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b) (hx : (g x).det ≠ 0)
    (e a : Fin m) :
    HasDerivAt (fun t : ℝ => WJ (GF g (x + t • Pi.single e 1)) (dgF g (x + t • Pi.single e 1)) a)
      (dWJ (GF g x) (dgF g x) (ddgF g x) e a) 0 := by
  have hG := hasMatDeriv_GF_line hC2 hx e
  have hC := hasDerivAt_ChrF_line hC2 hx e
  have h1 : HasDerivAt (fun t : ℝ => ∑ b, ∑ c, GF g (x + t • Pi.single e 1) b c
      * ChrF g (x + t • Pi.single e 1) a b c)
      (∑ b, ∑ c, (dInvJ (GF g x) (dgF g x) e b c * ChrF g x a b c
        + GF g x b c * dChrJ (GF g x) (dgF g x) (ddgF g x) e a b c)) 0 := by
    refine HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ => ?_
    refine ((hG b c).fun_mul (hC a b c)).congr_deriv ?_
    simp only [zero_smul, add_zero, dInvJ_eq_mat]
  have h2 : HasDerivAt (fun t : ℝ => ∑ b, GF g (x + t • Pi.single e 1) a b
      * ∑ c, ChrF g (x + t • Pi.single e 1) c b c)
      (∑ b, (dInvJ (GF g x) (dgF g x) e a b * ∑ c, ChrF g x c b c
        + GF g x a b * ∑ c, dChrJ (GF g x) (dgF g x) (ddgF g x) e c b c)) 0 := by
    refine HasDerivAt.fun_sum fun b _ => ?_
    refine ((hG a b).fun_mul (HasDerivAt.fun_sum fun c _ => hC c b c)).congr_deriv ?_
    simp only [zero_smul, add_zero, dInvJ_eq_mat]
  exact h1.sub h2

lemma isSymm_GF (hsym : ∀ y, IsSymmM (g y)) (x : Fin m → ℝ) : SymM (GF g x) := by
  have ht : (g x)ᵀ = g x := by ext a b; exact hsym x b a
  intro a b
  have h := congrFun (congrFun (Matrix.transpose_nonsing_inv (g x)) b) a
  rw [ht] at h
  simpa [GF, Matrix.transpose_apply] using h

lemma isSymm_dgF (hsym : ∀ y, IsSymmM (g y)) (x : Fin m → ℝ) (c : Fin m) : SymM (dgF g x c) := by
  intro a b
  have : (fun y => g y a b) = fun y => g y b a := funext fun y => hsym y a b
  simp only [dgF, Matrix.of_apply, this]

lemma isSymm_ddgF (hsym : ∀ y, IsSymmM (g y)) (x : Fin m → ℝ) (e c : Fin m) :
    SymM (ddgF g x e c) := by
  intro a b
  have : (fun y => g y a b) = fun y => g y b a := funext fun y => hsym y a b
  simp only [ddgF, Matrix.of_apply, this]

lemma hasDerivAt_jF_line (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b)
    (hsym : ∀ y, IsSymmM (g y)) (hx : (g x).det ≠ 0) (e : Fin m) :
    HasDerivAt (fun t : ℝ => jF g (x + t • Pi.single e 1)) (djJ (GF g x) (jF g x) (dgF g x) e) 0 := by
  have h0 : ((fun t : ℝ => g (x + t • Pi.single e 1)) 0).det ≠ 0 := by simpa using hx
  have h := hasDerivAt_sqrt_abs_det_path (hasMatDeriv_g_line hC2 e) h0
  simp only [zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  have htr : ((g x)⁻¹ * dgF g x e).trace = trbI (GF g x) (dgF g x e) :=
    trace_mul_eq_trbI _ (isSymm_dgF hsym x e)
  rw [htr, djJ, jF, trbI, GF]

end LineDerivatives

/-- **The Einstein–Hilbert / Palatini identity in coordinates**: for a metric field `g` on `ℝ^m`
with `C²` symmetric entries, at every point where `det g ≠ 0`,
`√|det g| g^{bc} Ric(g)_{bc} = √|det g| g^{ab}(Γ^c_{ad}Γ^d_{bc} − Γ^c_{ab}Γ^d_{cd}) + ∂_a(√|det g| W^a)`
with the coordinate Christoffel symbols, Ricci tensor and divergence (`ChrF`, `RicF`, `divF`). -/
theorem einsteinHilbert_palatini (hC2 : ∀ a b, ContDiff ℝ 2 fun y => g y a b)
    (hsym : ∀ y, IsSymmM (g y)) {x : Fin m → ℝ} (hx : (g x).det ≠ 0) :
    scalDensF g x = Qdens (GF g x) (jF g x) (dgF g x) + divF g x := by
  have hP : ∀ e a b c, pdv e (fun y => ChrF g y a b c) x
      = dChrJ (GF g x) (dgF g x) (ddgF g x) e a b c := fun e a b c =>
    (hasDerivAt_ChrF_line hC2 hx e a b c).deriv
  have hR : ∀ b c, RicF g x b c = RicJ (GF g x) (dgF g x) (ddgF g x) b c := fun b c => by
    simp only [RicF, RicJ, hP]
    rfl
  have hdiv : divF g x = divJ (GF g x) (jF g x) (dgF g x) (ddgF g x) := by
    simp only [divF, divJ, pdv, jWF]
    refine sum_congr rfl fun a _ => ?_
    have h := (hasDerivAt_jF_line hC2 hsym hx a).fun_mul (hasDerivAt_WJ_line hC2 hx a a)
    simp only [zero_smul, add_zero] at h
    exact h.deriv
  have h := palatini_jet (jF g x) (isSymm_GF hsym x) (isSymm_dgF hsym x) (isSymm_ddgF hsym x)
  rw [scalDensF, hdiv, ← h, scalDensJ]
  simp only [hR]

end Coordinates

/-- **Exact second-order resolvent expansion** of the inverse metric around a background `A`:
`(A + H)⁻¹ = A⁻¹ − A⁻¹HA⁻¹ + A⁻¹HA⁻¹H(A + H)⁻¹`, with the remainder explicitly quadratic in `H`. -/
theorem inv_add_second_order {m : ℕ} {A H : Mat m} (hA : IsUnit A.det) (hB : IsUnit (A + H).det) :
    (A + H)⁻¹ = A⁻¹ - A⁻¹ * H * A⁻¹ + A⁻¹ * H * A⁻¹ * H * (A + H)⁻¹ := by
  have h1 : (A + H)⁻¹ = A⁻¹ - A⁻¹ * H * (A + H)⁻¹ := by
    have h : A⁻¹ * (A + H) * (A + H)⁻¹ = A⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul _ hA, Matrix.add_mul, Matrix.one_mul] at h
    exact eq_sub_of_add_eq h
  have h2 : A⁻¹ * H * (A + H)⁻¹ = A⁻¹ * H * A⁻¹ - A⁻¹ * H * A⁻¹ * H * (A + H)⁻¹ := by
    conv_lhs => rw [h1]
    rw [Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  conv_lhs => rw [h1, h2]
  abel

/-! ### Smooth-coefficient Lemma 31 -/

section SmoothIdeal

variable {m : ℕ} [NeZero m] (b : LorentzMetric m)

/-- The `(e, n)`-independent `𝒥₂` part `(α/2) tr_b U₁ ⟨U₃, X⟩ − α ⟨S(U₁, U₃), X⟩` of the unreduced
form (from Lemma cov(1)). -/
def alphaJ₂ (α : ℝ) (U₁ X U₃ : Mat m) : ℝ :=
  (α / 2) * trb_g b U₁ * frob U₃ X - α * frob (symVar_g b U₁ U₃) X

/-- The `(e, n)`-independent `𝒥₃` part `−α ⟨S(U₁, U₂), X⟩`. -/
def alphaJ₃ (α : ℝ) (U₁ U₂ X : Mat m) : ℝ := -α * frob (symVar_g b U₁ U₂) X

/-- The unreduced off-diagonal form `α d_bP_b(n)[U₁](U₂,U₃) + β (U₁(n♯,·)·∂_ξP_b)(n)(U₂,U₃)`. -/
def PsiUnred (α β : ℝ) (n : Cov m) : Tri m := fun U₁ U₂ U₃ =>
  α * dMetricP_g b U₁ n U₂ U₃ + β * dP_g b n (contr_g b U₁ n) U₂ U₃

/-- The reduced coefficient `k = −(α − 2β)/2`. -/
def kRed (α β : ℝ) : ℝ := (α - 2 * β) * (-(1 / 2))

/-- Lemma cov(1) rearranged: the unreduced form is the reduced form `PsiRed_g (α − 2β)` plus the
`(e,n)`-independent `𝒥₂`, `𝒥₃` pieces. -/
lemma PsiUnred_eq (α β : ℝ) (n : Cov m) {U₁ U₂ U₃ : Mat m} (h₁ : IsSymmM U₁) (h₂ : IsSymmM U₂)
    (h₃ : IsSymmM U₃) :
    PsiUnred b α β n U₁ U₂ U₃ = kRed α β * dP_g b n (contr_g b U₁ n) U₂ U₃
      + alphaJ₂ b α U₁ (Pop_g b n U₂) U₃ + alphaJ₃ b α U₁ U₂ (Pop_g b n U₃) := by
  have e1 : Pform_g b n U₂ U₃ = frob U₃ (Pop_g b n U₂) := Pform_g_eq_frob b n U₂ h₃
  have e2 : Pform_g b n (symVar_g b U₁ U₂) U₃ = frob (symVar_g b U₁ U₂) (Pop_g b n U₃) := by
    rw [Pform_g, PformI_symm b.jb n b.inv_symM, ← Pform_g]
    exact Pform_g_eq_frob b n U₃ (symVar_g_isSymm b h₁ h₂)
  have e3 : Pform_g b n U₂ (symVar_g b U₁ U₃) = frob (symVar_g b U₁ U₃) (Pop_g b n U₂) :=
    Pform_g_eq_frob b n U₂ (symVar_g_isSymm b h₁ h₃)
  simp only [PsiUnred, alphaJ₂, alphaJ₃, kRed]
  rw [cov1_g b h₁, e1, e2, e3]
  ring

/-! #### Region (i): `b⁻¹(e, n) ≠ 0` -/

/-- `Θ₂` on region (i). -/
def ThetaR1₂ (α β : ℝ) (e n : Cov m) (U₁ X U₃ : Mat m) : ℝ :=
  -(kRed α β / bdot_g b e n) * frob (lvar_g b (contr_g b U₁ n) e U₃) X + alphaJ₂ b α U₁ X U₃

/-- `Θ₃` on region (i). -/
def ThetaR1₃ (α β : ℝ) (e n : Cov m) (U₁ U₂ X : Mat m) : ℝ :=
  -(kRed α β / bdot_g b e n) * frob (lvar_g b (contr_g b U₁ n) e U₂) X + alphaJ₃ b α U₁ U₂ X

/-- `X` on region (i): `U₁ ↦ k b⁻¹(U₁n♯, n)/b⁻¹(e, n)`. -/
def XR1 (α β : ℝ) (e n : Cov m) (U₁ : Mat m) : ℝ :=
  kRed α β / bdot_g b e n * bdot_g b (contr_g b U₁ n) n

/-- **Region (i) factorization** (`Θ₁ = 0`). -/
theorem PsiUnred_factor_R1 (α β : ℝ) {e n : Cov m} (he : bdot_g b e n ≠ 0) {U₁ U₂ U₃ : Mat m}
    (h₁ : IsSymmM U₁) (h₂ : IsSymmM U₂) (h₃ : IsSymmM U₃) :
    PsiUnred b α β n U₁ U₂ U₃ = 0 + ThetaR1₂ b α β e n U₁ (Pop_g b n U₂) U₃
      + ThetaR1₃ b α β e n U₁ U₂ (Pop_g b n U₃) + XR1 b α β e n U₁ * dP_g b n e U₂ U₃ := by
  have hL := lorentz_identity_g b (contr_g b U₁ n) e n h₂ h₃
  rw [PsiUnred_eq b α β n h₁ h₂ h₃]
  simp only [ThetaR1₂, ThetaR1₃, XR1]
  field_simp
  linear_combination kRed α β * hL

/-! #### Region (ii): `q_b(n) ≠ 0` -/

/-- `Θ₂` on region (ii). -/
def ThetaR2₂ (α β : ℝ) (n : Cov m) (U₁ X U₃ : Mat m) : ℝ :=
  kRed α β * dP_g b n (contr_g b U₁ n) (Phi_g b n X) U₃ + alphaJ₂ b α U₁ X U₃

/-- `Θ₃` on region (ii). -/
def ThetaR2₃ (α β : ℝ) (n : Cov m) (U₁ U₂ X : Mat m) : ℝ :=
  kRed α β * dP_g b n (contr_g b U₁ n) (sym n (Yof_g b n U₂)) (Phi_g b n X)
    + alphaJ₃ b α U₁ U₂ X

/-- **Region (ii) factorization** (`Θ₁ = 0`, `X = 0`). -/
theorem PsiUnred_factor_R2 (hm : (m : ℝ) ≠ 2) (α β : ℝ) (e : Cov m) {n : Cov m}
    (hq : qb_g b n ≠ 0) {U₁ U₂ U₃ : Mat m} (h₁ : IsSymmM U₁) (h₂ : IsSymmM U₂)
    (h₃ : IsSymmM U₃) :
    PsiUnred b α β n U₁ U₂ U₃ = 0 + ThetaR2₂ b α β n U₁ (Pop_g b n U₂) U₃
      + ThetaR2₃ b α β n U₁ U₂ (Pop_g b n U₃) + 0 * dP_g b n e U₂ U₃ := by
  have hzero : dP_g b n (contr_g b U₁ n) (sym n (Yof_g b n U₂)) (sym n (Yof_g b n U₃)) = 0 := by
    have h := dPcoreI_gauge n (contr_g b U₁ n) (Yof_g b n U₂) b.inv_symM
      (symI_symM n (Yof_g b n U₃))
    rw [PcoreI_symm n b.inv_symM, PcoreI_gauge_left n (Yof_g b n U₃) b.inv_symM
      (symI_symM _ _), add_zero] at h
    rw [dP_g, dPformI, ← symI_eq_sym, ← symI_eq_sym, h, mul_zero]
  have e2 := decomp_offcone_g b n U₂ hm hq
  have e3 := decomp_offcone_g b n U₃ hm hq
  have h1' : dP_g b n (contr_g b U₁ n) U₂ U₃ = dP_g b n (contr_g b U₁ n) (sym n (Yof_g b n U₂)) U₃
      + dP_g b n (contr_g b U₁ n) (Phi_g b n (Pop_g b n U₂)) U₃ := by
    conv_lhs => rw [e2, dP_g_add_left]
  have h2' : dP_g b n (contr_g b U₁ n) (sym n (Yof_g b n U₂)) U₃
      = dP_g b n (contr_g b U₁ n) (sym n (Yof_g b n U₂)) (Phi_g b n (Pop_g b n U₃)) := by
    conv_lhs => rw [e3, dP_g_add_right, hzero, zero_add]
  rw [PsiUnred_eq b α β n h₁ h₂ h₃, h1', h2']
  simp only [ThetaR2₂, ThetaR2₃]
  ring

/-! #### Region (iii): `q_b(e) ≠ 0` -/

/-- `Θ₁` on region (iii). -/
def ThetaR3₁ (α β : ℝ) (e n : Cov m) (X U₂ U₃ : Mat m) : ℝ :=
  kRed α β * dP_g b n (contr_g b (Phi_g b e X) n) U₂ U₃

/-- `Θ₂` on region (iii). -/
def ThetaR3₂ (α β : ℝ) (e : Cov m) (U₁ X U₃ : Mat m) : ℝ :=
  -kRed α β * frob (lvar_g b (Yof_g b e U₁) e U₃) X + alphaJ₂ b α U₁ X U₃

/-- `Θ₃` on region (iii). -/
def ThetaR3₃ (α β : ℝ) (e : Cov m) (U₁ U₂ X : Mat m) : ℝ :=
  -kRed α β * frob (lvar_g b (Yof_g b e U₁) e U₂) X + alphaJ₃ b α U₁ U₂ X

/-- `X` on region (iii): `U₁ ↦ 2k b⁻¹(Y_e(U₁), n)`. -/
def XR3 (α β : ℝ) (e n : Cov m) (U₁ : Mat m) : ℝ :=
  2 * kRed α β * bdot_g b (Yof_g b e U₁) n

/-- **Region (iii) factorization**. -/
theorem PsiUnred_factor_R3 (hm : (m : ℝ) ≠ 2) (α β : ℝ) {e : Cov m} (n : Cov m)
    (hq : qb_g b e ≠ 0) {U₁ U₂ U₃ : Mat m} (h₁ : IsSymmM U₁) (h₂ : IsSymmM U₂)
    (h₃ : IsSymmM U₃) :
    PsiUnred b α β n U₁ U₂ U₃ = ThetaR3₁ b α β e n (Pop_g b e U₁) U₂ U₃
      + ThetaR3₂ b α β e U₁ (Pop_g b n U₂) U₃ + ThetaR3₃ b α β e U₁ U₂ (Pop_g b n U₃)
      + XR3 b α β e n U₁ * dP_g b n e U₂ U₃ := by
  have e1 := decomp_offcone_g b e U₁ hm hq
  have hL := lorentz_identity_g b (Yof_g b e U₁) e n h₂ h₃
  have hv : contr_g b (sym e (Yof_g b e U₁)) n
      = bdot_g b e n • Yof_g b e U₁ + bdot_g b (Yof_g b e U₁) n • e :=
    contrI_symI _ _ _ b.inv_symM
  have hdP : dP_g b n (contr_g b U₁ n) U₂ U₃
      = dP_g b n (contr_g b (Phi_g b e (Pop_g b e U₁)) n) U₂ U₃
        + bdot_g b e n * dP_g b n (Yof_g b e U₁) U₂ U₃
        + bdot_g b (Yof_g b e U₁) n * dP_g b n e U₂ U₃ := by
    conv_lhs => rw [e1, contr_g_add_left, dP_g_add_dir, hv, dP_g_add_dir, dP_g_smul_dir,
      dP_g_smul_dir]
    ring
  rw [PsiUnred_eq b α β n h₁ h₂ h₃, hdP]
  simp only [ThetaR3₁, ThetaR3₂, ThetaR3₃, XR3]
  linear_combination kRed α β * hL

/-! #### Smoothness of the coefficients on the open regions -/

/-- Region (i) as a subset of `(e, n)`-space. -/
def region₁ : Set (Cov m × Cov m) := {p | bdot_g b p.1 p.2 ≠ 0}
/-- Region (ii). -/
def region₂ : Set (Cov m × Cov m) := {p | qb_g b p.2 ≠ 0}
/-- Region (iii). -/
def region₃ : Set (Cov m × Cov m) := {p | qb_g b p.1 ≠ 0}

lemma continuous_bdot_pair : Continuous fun p : Cov m × Cov m => bdot_g b p.1 p.2 := by
  simp only [bdot_g, bdotI]; fun_prop

lemma continuous_qb : Continuous fun x : Cov m => qb_g b x := by
  simp only [qb_g, qbI, bdotI]; fun_prop

theorem isOpen_region₁ : IsOpen (region₁ b) :=
  isOpen_ne_fun (continuous_bdot_pair b) continuous_const

theorem isOpen_region₂ : IsOpen (region₂ b) :=
  isOpen_ne_fun ((continuous_qb b).comp continuous_snd) continuous_const

theorem isOpen_region₃ : IsOpen (region₃ b) :=
  isOpen_ne_fun ((continuous_qb b).comp continuous_fst) continuous_const

/-- **Coverage** (Lemma 31): every pair of unit covectors off the signed null diagonal lies in one of
the three regions. -/
theorem mem_regions_of_not_diag {e n : Cov m}
    (h : ¬ (bdot_g b e n = 0 ∧ qb_g b n = 0 ∧ qb_g b e = 0)) :
    (e, n) ∈ region₁ b ∨ (e, n) ∈ region₂ b ∨ (e, n) ∈ region₃ b := by
  by_contra hc
  simp only [region₁, region₂, region₃, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact h ⟨hc.1, hc.2.1, hc.2.2⟩

section Smooth

variable (α β : ℝ) (U₁ U₂ U₃ X : Mat m)

theorem contDiffOn_ThetaR1₂ :
    ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => ThetaR1₂ b α β p.1 p.2 U₁ X U₃) (region₁ b) := by
  simp only [ThetaR1₂, alphaJ₂, region₁, bdot_g, bdotI, lvar_g, lvarI, symI, contr_g, contrI,
    frob, Matrix.sub_apply, Matrix.of_apply]
  fun_prop (disch := exact fun x hx => hx)

theorem contDiffOn_ThetaR1₃ :
    ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => ThetaR1₃ b α β p.1 p.2 U₁ U₂ X) (region₁ b) := by
  simp only [ThetaR1₃, alphaJ₃, region₁, bdot_g, bdotI, lvar_g, lvarI, symI, contr_g, contrI,
    frob, Matrix.sub_apply, Matrix.of_apply]
  fun_prop (disch := exact fun x hx => hx)

theorem contDiffOn_XR1 :
    ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => XR1 b α β p.1 p.2 U₁) (region₁ b) := by
  simp only [XR1, region₁, bdot_g, bdotI, contr_g, contrI]
  fun_prop (disch := exact fun x hx => hx)

theorem contDiffOn_ThetaR2₂ :
    ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => ThetaR2₂ b α β p.2 U₁ X U₃) (region₂ b) := by
  simp only [ThetaR2₂, region₂, qb_g, qbI, bdotI, dP_g, dPformI, dPcoreI, contr_g, contrI,
    Phi_g, PhiI, trRevInvI, ipbI, trbI, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  fun_prop (disch := first | exact fun x hx => hx | exact fun x hx => mul_ne_zero hx b.jb_ne_zero)

theorem contDiffOn_ThetaR2₃ :
    ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => ThetaR2₃ b α β p.2 U₁ U₂ X) (region₂ b) := by
  simp only [ThetaR2₃, region₂, qb_g, qbI, bdotI, dP_g, dPformI, dPcoreI, contr_g, contrI,
    Phi_g, PhiI, trRevInvI, ipbI, trbI, Yof_g, YofI, sym, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  fun_prop (disch := first | exact fun x hx => hx | exact fun x hx => mul_ne_zero hx b.jb_ne_zero)

theorem contDiffOn_ThetaR3₁ :
    ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => ThetaR3₁ b α β p.1 p.2 X U₂ U₃) (region₃ b) := by
  simp only [ThetaR3₁, region₃, qb_g, qbI, bdotI, dP_g, dPformI, dPcoreI, contr_g, contrI,
    Phi_g, PhiI, trRevInvI, ipbI, trbI, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  fun_prop (disch := first | exact fun x hx => hx | exact fun x hx => mul_ne_zero hx b.jb_ne_zero)

theorem contDiffOn_ThetaR3₂ :
    ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => ThetaR3₂ b α β p.1 U₁ X U₃) (region₃ b) := by
  simp only [ThetaR3₂, region₃, qb_g, qbI, bdotI, lvar_g, lvarI, symI, contrI, Yof_g,
    YofI, frob, Matrix.sub_apply, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  fun_prop (disch := exact fun x hx => hx)

theorem contDiffOn_ThetaR3₃ :
    ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => ThetaR3₃ b α β p.1 U₁ U₂ X) (region₃ b) := by
  simp only [ThetaR3₃, region₃, qb_g, qbI, bdotI, lvar_g, lvarI, symI, contrI, Yof_g,
    YofI, frob, Matrix.sub_apply, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  fun_prop (disch := exact fun x hx => hx)

theorem contDiffOn_XR3 :
    ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => XR3 b α β p.1 p.2 U₁) (region₃ b) := by
  simp only [XR3, region₃, qb_g, qbI, bdot_g, bdotI, contrI, Yof_g, YofI, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  fun_prop (disch := exact fun x hx => hx)

end Smooth

/-! #### Multilinearity of the coefficients -/

section Multilinear

variable (α β : ℝ)

lemma isTrilinear_alphaJ₂ : IsTrilinear fun U₁ X U₃ => alphaJ₂ b α U₁ X U₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [alphaJ₂] <;> ring

lemma isTrilinear_alphaJ₃ : IsTrilinear fun U₁ U₂ X => alphaJ₃ b α U₁ U₂ X := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [alphaJ₃] <;> ring

lemma isTrilinear_ThetaR1₂ (e n : Cov m) : IsTrilinear (ThetaR1₂ b α β e n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [ThetaR1₂, alphaJ₂] <;> ring

lemma isTrilinear_ThetaR1₃ (e n : Cov m) : IsTrilinear (ThetaR1₃ b α β e n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [ThetaR1₃, alphaJ₃] <;> ring

lemma isTrilinear_ThetaR2₂ (n : Cov m) : IsTrilinear (ThetaR2₂ b α β n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [ThetaR2₂, alphaJ₂] <;> ring

lemma isTrilinear_ThetaR2₃ (n : Cov m) : IsTrilinear (ThetaR2₃ b α β n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp [ThetaR2₃, alphaJ₃, ← symI_eq_sym, symI_add_right, symI_smul_right] <;> ring

lemma isTrilinear_ThetaR3₁ (e n : Cov m) : IsTrilinear (ThetaR3₁ b α β e n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [ThetaR3₁] <;> ring

lemma isTrilinear_ThetaR3₂ (e : Cov m) : IsTrilinear (ThetaR3₂ b α β e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [ThetaR3₂, alphaJ₂] <;> ring

lemma isTrilinear_ThetaR3₃ (e : Cov m) : IsTrilinear (ThetaR3₃ b α β e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [ThetaR3₃, alphaJ₃] <;> ring

end Multilinear

/-! #### The packaged statement -/

/-- **Smooth coefficients of the covariance ideal** on a set `s` of pairs `(e, n)`: coefficient
functions, trilinear resp. linear in the arrays and `C^∞` in `(e, n)` on `s`, which factor the
unreduced off-diagonal form through `P_b(e)U₁`, `P_b(n)U₂`, `P_b(n)U₃` and `(e·∂_ξP_b)(n)`. -/
structure SmoothIdealCoeffs (α β : ℝ) (s : Set (Cov m × Cov m)) where
  /-- The `𝒥₁` coefficient. -/
  Θ₁ : Cov m → Cov m → Tri m
  /-- The `𝒥₂` coefficient. -/
  Θ₂ : Cov m → Cov m → Tri m
  /-- The `𝒥₃` coefficient. -/
  Θ₃ : Cov m → Cov m → Tri m
  /-- The `𝒥₄` coefficient. -/
  X : Cov m → Cov m → Mat m → ℝ
  trilinear₁ : ∀ e n, IsTrilinear (Θ₁ e n)
  trilinear₂ : ∀ e n, IsTrilinear (Θ₂ e n)
  trilinear₃ : ∀ e n, IsTrilinear (Θ₃ e n)
  linear_X : ∀ e n (U U' : Mat m) (r : ℝ), X e n (U + U') = X e n U + X e n U' ∧
    X e n (r • U) = r * X e n U
  smooth₁ : ∀ A B C, ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => Θ₁ p.1 p.2 A B C) s
  smooth₂ : ∀ A B C, ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => Θ₂ p.1 p.2 A B C) s
  smooth₃ : ∀ A B C, ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => Θ₃ p.1 p.2 A B C) s
  smooth_X : ∀ A, ContDiffOn ℝ ∞ (fun p : Cov m × Cov m => X p.1 p.2 A) s
  factor : ∀ e n, (e, n) ∈ s → ∀ U₁ U₂ U₃, IsSymmM U₁ → IsSymmM U₂ → IsSymmM U₃ →
    PsiUnred b α β n U₁ U₂ U₃ = Θ₁ e n (Pop_g b e U₁) U₂ U₃ + Θ₂ e n U₁ (Pop_g b n U₂) U₃
      + Θ₃ e n U₁ U₂ (Pop_g b n U₃) + X e n U₁ * dP_g b n e U₂ U₃

/-- The explicit coefficients on region (i) `b⁻¹(e, n) ≠ 0`. -/
def smoothCoeffs₁ (α β : ℝ) : SmoothIdealCoeffs b α β (region₁ b) where
  Θ₁ _ _ := 0
  Θ₂ e n := ThetaR1₂ b α β e n
  Θ₃ e n := ThetaR1₃ b α β e n
  X e n := XR1 b α β e n
  trilinear₁ _ _ := isTrilinear_zero
  trilinear₂ e n := isTrilinear_ThetaR1₂ b α β e n
  trilinear₃ e n := isTrilinear_ThetaR1₃ b α β e n
  linear_X e n U U' r := ⟨by simp only [XR1, contr_g_add_left, bdot_g, bdotI_add_left]; ring,
    by simp only [XR1, contr_g_smul_left, bdot_g, bdotI_smul_left]; ring⟩
  smooth₁ _ _ _ := contDiffOn_const
  smooth₂ A B C := contDiffOn_ThetaR1₂ b α β A C B
  smooth₃ A B C := contDiffOn_ThetaR1₃ b α β A B C
  smooth_X A := contDiffOn_XR1 b α β A
  factor _ _ hp _ _ _ h₁ h₂ h₃ := by
    simpa using PsiUnred_factor_R1 b α β hp h₁ h₂ h₃

/-- The explicit coefficients on region (ii) `q_b(n) ≠ 0`. -/
def smoothCoeffs₂ (hm : (m : ℝ) ≠ 2) (α β : ℝ) : SmoothIdealCoeffs b α β (region₂ b) where
  Θ₁ _ _ := 0
  Θ₂ _ n := ThetaR2₂ b α β n
  Θ₃ _ n := ThetaR2₃ b α β n
  X _ _ _ := 0
  trilinear₁ _ _ := isTrilinear_zero
  trilinear₂ _ n := isTrilinear_ThetaR2₂ b α β n
  trilinear₃ _ n := isTrilinear_ThetaR2₃ b α β n
  linear_X _ _ _ _ _ := ⟨by ring, by ring⟩
  smooth₁ _ _ _ := contDiffOn_const
  smooth₂ A B C := contDiffOn_ThetaR2₂ b α β A C B
  smooth₃ A B C := contDiffOn_ThetaR2₃ b α β A B C
  smooth_X _ := contDiffOn_const
  factor e _ hp _ _ _ h₁ h₂ h₃ := by
    simpa using PsiUnred_factor_R2 b hm α β e hp h₁ h₂ h₃

/-- The explicit coefficients on region (iii) `q_b(e) ≠ 0`. -/
def smoothCoeffs₃ (hm : (m : ℝ) ≠ 2) (α β : ℝ) : SmoothIdealCoeffs b α β (region₃ b) where
  Θ₁ e n := ThetaR3₁ b α β e n
  Θ₂ e _ := ThetaR3₂ b α β e
  Θ₃ e _ := ThetaR3₃ b α β e
  X e n := XR3 b α β e n
  trilinear₁ e n := isTrilinear_ThetaR3₁ b α β e n
  trilinear₂ e _ := isTrilinear_ThetaR3₂ b α β e
  trilinear₃ e _ := isTrilinear_ThetaR3₃ b α β e
  linear_X e n U U' r := ⟨by simp only [XR3, Yof_g_add, bdot_g, bdotI_add_left]; ring,
    by simp only [XR3, Yof_g_smul, bdot_g, bdotI_smul_left]; ring⟩
  smooth₁ A B C := contDiffOn_ThetaR3₁ b α β B C A
  smooth₂ A B C := contDiffOn_ThetaR3₂ b α β A C B
  smooth₃ A B C := contDiffOn_ThetaR3₃ b α β A B C
  smooth_X A := contDiffOn_XR3 b α β A
  factor _ n hp _ _ _ h₁ h₂ h₃ := PsiUnred_factor_R3 b hm α β n hp h₁ h₂ h₃

/-- **Smooth-coefficient Lemma 31** (`offdiag_smooth_covariance_ideal`): for every constant
Lorentzian `b` (`m ≠ 2`) and all `α, β`, each of the three open regions
`{b⁻¹(e,n) ≠ 0}`, `{q_b(n) ≠ 0}`, `{q_b(e) ≠ 0}` carries explicit coefficients, `C^∞` in `(e, n)`
and multilinear in the arrays, factoring the unreduced form
`α d_bP_b(n)[U₁](U₂,U₃) + β (U₁n♯·∂_ξP_b)(n)(U₂,U₃)` through `𝒥₁ + 𝒥₂ + 𝒥₃ + 𝒥₄`; and every
`(e, n)` off `{b⁻¹(e,n) = q_b(n) = q_b(e) = 0}` lies in one of the regions. -/
theorem offdiag_smooth_covariance_ideal (hm : (m : ℝ) ≠ 2) (α β : ℝ) :
    IsOpen (region₁ b) ∧ IsOpen (region₂ b) ∧ IsOpen (region₃ b) ∧
      Nonempty (SmoothIdealCoeffs b α β (region₁ b)) ∧
      Nonempty (SmoothIdealCoeffs b α β (region₂ b)) ∧
      Nonempty (SmoothIdealCoeffs b α β (region₃ b)) ∧
      ∀ e n : Cov m, ¬ (bdot_g b e n = 0 ∧ qb_g b n = 0 ∧ qb_g b e = 0) →
        (e, n) ∈ region₁ b ∨ (e, n) ∈ region₂ b ∨ (e, n) ∈ region₃ b :=
  ⟨isOpen_region₁ b, isOpen_region₂ b, isOpen_region₃ b, ⟨smoothCoeffs₁ b α β⟩,
    ⟨smoothCoeffs₂ b hm α β⟩, ⟨smoothCoeffs₃ b hm α β⟩, fun _ _ h => mem_regions_of_not_diag b h⟩

end SmoothIdeal

end VacuumTransport

end
