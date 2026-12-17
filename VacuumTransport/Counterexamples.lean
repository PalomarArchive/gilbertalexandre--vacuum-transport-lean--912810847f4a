module

public import VacuumTransport.SubprincipalIdeal

/-!
# The three negative controls of Section 6

1. **Nonparallel three-wave beat** (`m = 4`): `e = (1,1,0,0)/√2`, `n = (1,0,1,0)/√2`,
   `H = diag(0,0,1,−1)`, `E = diag(0,1,0,−1)`.  Both covectors are null, `P_b(e)H = 0`,
   `P_b(n)E = 0`, `b⁻¹(e,n) = −½`, the subprincipal beat pairings are nonzero, and the exact symbol
   `P_b(Nn + Le)E` has normalised size `O(L/N) → 0` while its unnormalised size `/N` is `≍ L → ∞`.
2. **Fixed-gap failure of high-slot kernel transfer**: with `a = (0,0,t,0)`, `b₀ = (0,1,0,0)`,
   `c = a + b₀`, `W = c ⊙ dx²` is pure gauge for `c` but `P_b(b₀)W ≠ 0` for every `t ≠ 0`.
3. **`H₄(∂_z)δ₀`**: `H₄ = ∂₁⁴ − 6∂₁²∂₂² + ∂₂⁴` at the origin annihilates the whole ideal generated
   by `|z|² = z₁² + z₂²` (algebraic support `(M17)`), yet `H₄((z₁² − z₂²)²) = 96`.
-/

@[expose] public section

open Finset Filter Topology MvPolynomial

set_option linter.unusedSectionVars false

noncomputable section

namespace VacuumTransport

namespace Control1

lemma s_sq : s ^ 2 = 1 / 2 := by
  unfold s; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

lemma η4 : (η (0 : Fin 4) = -1) ∧ η (1 : Fin 4) = 1 ∧ η (2 : Fin 4) = 1 ∧ η (3 : Fin 4) = 1 :=
  η_four

theorem qb_e : qb e = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := η4
  simp [qb, bdot, Fin.sum_univ_four, e, h0, h1, h2, h3]

theorem qb_n : qb n = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := η4
  simp [qb, bdot, Fin.sum_univ_four, n, h0, h1, h2, h3]

theorem bdot_e_n : bdot e n = -(1 / 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := η4
  simp [bdot, Fin.sum_univ_four, e, n, h0, h1, h2, h3]
  nlinarith [s_sq]

lemma contr_H_e : contr H e = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := η4
  funext c; fin_cases c <;> simp [contr, Fin.sum_univ_four, H, e, h0, h1, h2, h3]

lemma contr_E_n : contr E n = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := η4
  funext c; fin_cases c <;> simp [contr, Fin.sum_univ_four, E, n, h0, h1, h2, h3]

lemma trb_H : trb H = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := η4
  simp [trb, Fin.sum_univ_four, H, h0, h1, h2, h3]

lemma trb_E : trb E = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := η4
  simp [trb, Fin.sum_univ_four, E, h0, h1, h2, h3]

/-- The long wave is a physical (transverse trace-free) kernel element: `P_b(e) H = 0`. -/
theorem Pop_e_H : Pop e H = 0 := by
  ext d c; simp [Pop, contr_H_e, trb_H, qb_e]

/-- The short waves are physical kernel elements: `P_b(n) E = 0`. -/
theorem Pop_n_E : Pop n E = 0 := by
  ext d c; simp [Pop, contr_E_n, trb_E, qb_n]

lemma ipb_E_E : ipb E E = 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := η4
  simp [ipb, Fin.sum_univ_four, E, h0, h1, h2, h3]; norm_num

/-- The mixed-test (subprincipal) beat pairing `(e·∂_ξ P_b)(n)(E, E) = 1 ≠ 0`. -/
theorem beat_mixed_pairing : dP n e E E = 1 := by
  simp only [dP, contr_E_n, trb_E, bdot_zero_left, bdot_zero_right, ipb_E_E]
  rw [bdot_comm, bdot_e_n]; ring

/-- The `(M15)` beat pairing `σ · (−½)(v·∂_ξP_b)(n)(E, E)`, `v = H(n♯, ·)`, equals `σ / 2`. -/
theorem beat_psi_pairing (σ : ℝ) : PsiRed n σ H E E = σ / 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := η4
  have hv : contr H n = ![0, 0, s, 0] := by
    funext c; fin_cases c <;> simp [contr, Fin.sum_univ_four, H, n, h0, h1, h2, h3]
  have hb : bdot n ![0, 0, s, 0] = 1 / 2 := by
    simp [bdot, Fin.sum_univ_four, n, h0, h1, h2, h3]; nlinarith [s_sq]
  simp only [PsiRed, dP, hv, contr_E_n, trb_E, bdot_zero_left, bdot_zero_right, ipb_E_E, hb]
  ring

theorem beat_nonzero : dP n e E E ≠ 0 := by rw [beat_mixed_pairing]; norm_num

/-- The exact symbol `P_b(N n + L e) E` (no expansion error). -/
theorem Pop_shifted (N L : ℝ) :
    Pop (N • n + L • e) E = !![L ^ 2 / 4, -((N + L) * L / 4), 0, 0;
      -((N + L) * L / 4), N * L / 2 + L ^ 2 / 4, N * L / 4, 0;
      0, N * L / 4, -(L ^ 2 / 4), 0;
      0, 0, 0, -(N * L / 2) - L ^ 2 / 4] := by
  obtain ⟨h0, h1, h2, h3⟩ := η4
  have hs := s_sq
  ext d c
  fin_cases d <;> fin_cases c <;>
    simp [Pop, contr, trb, qb, bdot, Fin.sum_univ_four, E, n, e, h0, h1, h2, h3] <;>
    ring_nf <;> simp only [hs] <;> ring

/-- Euclidean `|N n + L e|² = N² + NL + L²`. -/
theorem nsq_shifted (N L : ℝ) : nsq (N • n + L • e) = N ^ 2 + N * L + L ^ 2 := by
  have hs := s_sq
  simp [nsq, edot, Fin.sum_univ_four, n, e]
  ring_nf; simp only [hs]; ring

/-- Entrywise: the normalised residual is `O(L/N)` for `0 ≤ L ≤ N`. -/
theorem normalized_bound {N L : ℝ} (hN : 0 < N) (hL : 0 ≤ L) (hLN : L ≤ N) (i j : Fin 4) :
    |Pop (N • n + L • e) E i j| / nsq (N • n + L • e) ≤ L / N := by
  have hnsq : N ^ 2 ≤ nsq (N • n + L • e) := by rw [nsq_shifted]; nlinarith
  have hpos : 0 < nsq (N • n + L • e) := lt_of_lt_of_le (by positivity) hnsq
  have hent : |Pop (N • n + L • e) E i j| ≤ N * L := by
    rw [Pop_shifted]
    have hLL : L ^ 2 ≤ N * L := by nlinarith
    fin_cases i <;> fin_cases j <;> simp <;>
      first
      | (rw [abs_le]; constructor <;> nlinarith)
      | positivity
      | nlinarith
  rw [div_le_div_iff₀ hpos hN]
  calc |Pop (N • n + L • e) E i j| * N ≤ N * L * N := by gcongr
    _ = L * N ^ 2 := by ring
    _ ≤ L * nsq (N • n + L • e) := by gcongr

/-- The unnormalised forcing grows: the `(1,2)` entry is exactly `NL/4`. -/
theorem unnormalized_entry (N L : ℝ) : Pop (N • n + L • e) E 1 2 = N * L / 4 := by
  rw [Pop_shifted]; simp

/-- **Control 1 asymptotics** along `1 ≪ L_k ≪ N_k`: the normalised principal residual tends to `0`
(so `(M12)` holds) while the unnormalised residual divided by `N_k` tends to `∞` (so the forcing in
`(M9)` is unbounded). -/
theorem control1_limits {N L : ℕ → ℝ} (hNpos : ∀ k, 0 < N k) (hLpos : ∀ k, 0 ≤ L k)
    (hLN : ∀ k, L k ≤ N k) (hL : Tendsto L atTop atTop)
    (hratio : Tendsto (fun k => L k / N k) atTop (𝓝 0)) :
    (∀ i j, Tendsto (fun k => |Pop (N k • n + L k • e) E i j| / nsq (N k • n + L k • e))
      atTop (𝓝 0)) ∧
    Tendsto (fun k => |Pop (N k • n + L k • e) E 1 2| / N k) atTop atTop := by
  constructor
  · intro i j
    refine squeeze_zero (fun k => div_nonneg (abs_nonneg _)
      (by rw [nsq_shifted]; nlinarith [hNpos k, hLpos k])) (fun k => normalized_bound (hNpos k) (hLpos k)
      (hLN k) i j) hratio
  · have : (fun k => |Pop (N k • n + L k • e) E 1 2| / N k) = fun k => L k / 4 := by
      funext k
      rw [unnormalized_entry, abs_of_nonneg (by have := hNpos k; have := hLpos k; positivity)]
      field_simp [(hNpos k).ne']
    rw [this]
    exact hL.atTop_div_const (by norm_num)

end Control1

namespace Control2

variable (t : ℝ)

/-- `W` is pure gauge for the high frequency `c`: `P_b(c) W = 0`. -/
theorem Pop_c_W : Pop (c t) (W t) = 0 := Pop_gauge _ _

/-- The `(0,0)` entry of `P_b(b₀) W` is `−t`. -/
theorem Pop_b0_W_entry : Pop b₀ (W t) 0 0 = -t := by
  obtain ⟨h0, h1, h2, h3⟩ := Control1.η4
  simp [Pop, contr, trb, qb, bdot, Fin.sum_univ_four, W, c, a, b₀, dx2, sym, h0, h1, h2, h3]

/-- **Control 2**: `W` is not in the kernel of `P_b(b₀)` for any `t ≠ 0`, although it is pure gauge
for `c = b₀ + a`; the defect is linear in the gap `t = |a|/|b₀|`. -/
theorem Pop_b0_W_ne_zero {t : ℝ} (ht : t ≠ 0) : Pop b₀ (W t) ≠ 0 := by
  intro h
  have := Pop_b0_W_entry t
  rw [h] at this; simp at this; exact ht this

/-- The kernel defect `P_b(b₀) W = t · P_b(b₀)(dx² ⊙ dx²)` vanishes only to first order in `t`. -/
theorem Pop_b0_W_linear : Pop b₀ (W t) = t • Pop b₀ (sym dx2 dx2) := by
  have : W t = sym b₀ dx2 + t • sym dx2 dx2 := by
    have ha : a t = t • dx2 := by funext i; fin_cases i <;> simp [a, dx2]
    simp only [W, c, sym_add_left, ha, sym_smul_left]; abel
  rw [this, Pop_add, Pop_gauge, zero_add, Pop_smul]

end Control2

namespace Control3

lemma single_two_add (i : Fin 2) (a b : ℕ) :
    (Finsupp.single i a + Finsupp.single i b : Fin 2 →₀ ℕ) = Finsupp.single i (a + b) := by
  rw [Finsupp.single_add]

/-- Taylor coefficients: `H₄(P) = 24 (c₄₀ − c₂₂ + c₀₄)`. -/
theorem H4_eq_coeff (P : MvPolynomial (Fin 2) ℝ) :
    H4 P = 24 * P.coeff (Finsupp.single 0 4)
      - 24 * P.coeff (Finsupp.single 0 2 + Finsupp.single 1 2)
      + 24 * P.coeff (Finsupp.single 1 4) := by
  unfold H4
  simp only [eval_zero, constantCoeff_eq, Function.iterate_succ_apply', Function.iterate_zero_apply,
    coeff_pderiv, zero_add, add_assoc, single_two_add, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply]
  norm_num
  ring

/-- `coeff μ (z_i² Q) = coeff (μ − 2e_i) Q` if `2e_i ≤ μ`, else `0`. -/
lemma coeff_X_sq_mul (i : Fin 2) (μ : Fin 2 →₀ ℕ) (Q : MvPolynomial (Fin 2) ℝ) :
    (X i ^ 2 * Q).coeff μ = if Finsupp.single i 2 ≤ μ then Q.coeff (μ - Finsupp.single i 2)
      else 0 := by
  rw [X_pow_eq_monomial, coeff_monomial_mul', one_mul]

/-- **`H₄(∂_z)δ₀` annihilates the ideal `(|z|²)`**, in particular every `|z|² Q` with
`deg Q ≤ 1`, so it satisfies the algebraic support condition `(M17)`. -/
theorem H4_kills_ideal (Q : MvPolynomial (Fin 2) ℝ) : H4 ((X 0 ^ 2 + X 1 ^ 2) * Q) = 0 := by
  rw [H4_eq_coeff, add_mul]
  simp only [MvPolynomial.coeff_add, coeff_X_sq_mul, Finsupp.single_le_iff]
  have e1 : (Finsupp.single 0 4 - Finsupp.single 0 2 : Fin 2 →₀ ℕ) = Finsupp.single 0 2 := by
    ext j; fin_cases j <;> simp
  have e2 : (Finsupp.single 1 4 - Finsupp.single 1 2 : Fin 2 →₀ ℕ) = Finsupp.single 1 2 := by
    ext j; fin_cases j <;> simp
  have e3 : (Finsupp.single 0 2 + Finsupp.single 1 2 - Finsupp.single 0 2 : Fin 2 →₀ ℕ)
      = Finsupp.single 1 2 := by ext j; fin_cases j <;> simp
  have e4 : (Finsupp.single 0 2 + Finsupp.single 1 2 - Finsupp.single 1 2 : Fin 2 →₀ ℕ)
      = Finsupp.single 0 2 := by ext j; fin_cases j <;> simp
  simp [e1, e2, e3, e4, Finsupp.single_apply]
  ring

/-- `(z₁² − z₂²)² = z₁⁴ − 2 z₁² z₂² + z₂⁴` in monomials. -/
lemma sq_expand : ((X 0 ^ 2 - X 1 ^ 2) ^ 2 : MvPolynomial (Fin 2) ℝ)
    = monomial (Finsupp.single 0 4) 1 - monomial (Finsupp.single 0 2 + Finsupp.single 1 2) 2
      + monomial (Finsupp.single 1 4) 1 := by
  have h1 : (monomial (Finsupp.single 0 2 + Finsupp.single 1 2) 2 : MvPolynomial (Fin 2) ℝ)
      = 2 * (X 0 ^ 2 * X 1 ^ 2) := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      show (2 : MvPolynomial (Fin 2) ℝ) = C 2 from (map_ofNat C 2).symm, C_mul_monomial, mul_one]
  rw [h1, ← X_pow_eq_monomial, ← X_pow_eq_monomial]; ring

/-- **Control 3**: `H₄((z₁² − z₂²)²) = 96 ≠ 0`. -/
theorem H4_obstruction : H4 ((X 0 ^ 2 - X 1 ^ 2) ^ 2) = 96 := by
  rw [H4_eq_coeff, sq_expand]
  have n1 : (Finsupp.single 0 4 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 + Finsupp.single 1 2 := by
    intro h; have := congrArg (fun f => f 0) h; simp at this
  have n2 : (Finsupp.single 0 4 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 4 := by
    intro h; have := congrArg (fun f => f 0) h; simp at this
  have n3 : (Finsupp.single 0 2 + Finsupp.single 1 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 4 := by
    intro h; have := congrArg (fun f => f 1) h; simp at this
  simp only [MvPolynomial.coeff_add, coeff_sub, coeff_monomial, ite_true, n1, n1.symm,
    n2, n2.symm, n3, n3.symm, ite_false]
  norm_num

theorem H4_obstruction_ne_zero : H4 ((X 0 ^ 2 - X 1 ^ 2) ^ 2) ≠ 0 := by
  rw [H4_obstruction]; norm_num

end Control3

end VacuumTransport

end
