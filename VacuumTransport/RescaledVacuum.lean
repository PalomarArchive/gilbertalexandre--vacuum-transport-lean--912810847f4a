module

public import VacuumTransport.AntipodalAndEL
public import VacuumTransport.VacuumSequence.Local

/-!
# Rescaling the vacuum equation on a shrinking chart

Write `x = c + ρ y` and `w(y) = (ψ h)(x)/ρ`. We compute the flux of the
coordinate Einstein action on this very field, with coefficients equal to the
frozen bilinear form off the outer cutoff. The derivative of the cutoff in the
first slot and the divergence of the cutoff flux in the second slot are
kept separate. Ricci flatness supplies the equation on symmetric tests.
-/

@[expose] public section

noncomputable section

namespace VacuumTransport.Microlocal.Rescaling

open Finset Filter Topology Set
open scoped ContDiff

variable {m : ℕ}

abbrev Point (m : ℕ) := Fin m → ℝ
abbrev Field (m : ℕ) := Point m → Mat m

/-- The affine change of coordinates on the cell. -/
def chart (c : Point m) (ρ : ℝ) (y : Point m) : Point m := c + ρ • y

/-- The field in the normalized chart. -/
def wave (c : Point m) (ρ : ℝ) (ψ : Point m → ℝ) (h : Field m) (y : Point m) : Mat m :=
  (ρ⁻¹ * ψ (chart c ρ y)) • h (chart c ρ y)

/-- The part of the gradient that differentiates the cutoff. -/
def cutJet (ψ : Point m → ℝ) (h : Field m) (x : Point m) : Arr m :=
  fun β => pdv β ψ x • h x

/-- The flux with the derivative falling on the cutoff in the second slot. -/
def cutFlux (G h : Field m) (ψ : Point m → ℝ) (α : Fin m) (E : Fin m × Fin m)
    (x : Point m) : ℝ :=
  Cform (G x) (unitArr α E.1 E.2) (cutJet ψ h x)

/-- Both product-rule errors in the original coordinates. -/
def cutoffError (G h : Field m) (ψ : Point m → ℝ) (E : Fin m × Fin m) (x : Point m) : ℝ :=
  ∑ α, (pdv α ψ x * coordFlux G h α E x + pdv α (cutFlux G h ψ α E) x)

/-- The complete force in the rescaled coordinates, before symmetrizing in `E`. -/
def force (c : Point m) (ρ : ℝ) (g h : Field m) (ψ : Point m → ℝ)
    (E : Fin m × Fin m) (y : Point m) : ℝ :=
  let x := chart c ρ y
  ρ * (ψ x * coordF (g + h) g E x + cutoffError (g + h) h ψ E x)

variable {c : Point m} {ρ : ℝ} {g G h : Field m} {ψ : Point m → ℝ}

private lemma pdv_path {f : Point m → ℝ} {x : Point m} (hf : DifferentiableAt ℝ f x)
    (α : Fin m) :
    HasDerivAt (fun t : ℝ => f (x + t • Pi.single α 1)) (pdv α f x) 0 :=
  (hasDerivAt_line_of_differentiableAt hf _).congr_deriv (pdv_eq_fderiv hf α).symm

private lemma rescale_path {f : Point m → ℝ} {v : ℝ} {y : Point m} {α : Fin m}
    (hf : HasDerivAt (fun t : ℝ => f (chart c ρ y + t • Pi.single α 1)) v 0) :
    HasDerivAt (fun t : ℝ => f (chart c ρ (y + t • Pi.single α 1))) (v * ρ) 0 := by
  have hd : HasDerivAt (fun t : ℝ => ρ * t) ρ 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul ρ
  have hf' : HasDerivAt (fun t : ℝ => f (chart c ρ y + t • Pi.single α 1)) v
      (ρ * 0) := by simpa using hf
  have he : ∀ t : ℝ, chart c ρ (y + t • Pi.single α 1) =
      chart c ρ y + (ρ * t) • Pi.single α 1 := by
    intro t
    simp [chart, smul_add, mul_smul, add_assoc]
  simp_rw [he]
  exact hf'.comp 0 hd

/-- The factors `ρ` and `ρ⁻¹` cancel in the gradient. -/
theorem wave_jet (hr : 0 < ρ) (hψ : ContDiff ℝ 2 ψ)
    (hh : ∀ a b, ContDiff ℝ 2 fun x => h x a b) (c y : Point m) :
    dgF (wave c ρ ψ h) y =
      ψ (chart c ρ y) • dgF h (chart c ρ y) + cutJet ψ h (chart c ρ y) := by
  funext β
  ext a b
  have h₁ := pdv_path (hψ.differentiable (by norm_num) (chart c ρ y)) β
  have h₂ := pdv_path ((hh a b).differentiable (by norm_num) (chart c ρ y)) β
  have hd := rescale_path (f := fun x => ρ⁻¹ * ψ x * h x a b) ((h₁.const_mul ρ⁻¹).fun_mul h₂)
  change deriv (fun t : ℝ => ρ⁻¹ * ψ (chart c ρ (y + t • Pi.single β 1)) *
    h (chart c ρ (y + t • Pi.single β 1)) a b) 0 = _
  rw [hd.deriv]
  simp only [zero_smul, add_zero, Pi.add_apply, dgF, Matrix.of_apply, Matrix.add_apply, Pi.smul_apply,
    Matrix.smul_apply, cutJet, smul_eq_mul]
  field_simp
  ring

theorem wave_regular (hψ : ContDiff ℝ 2 ψ) (hh : ∀ a b, ContDiff ℝ 2 fun x => h x a b)
    (c : Point m) (ρ : ℝ) (a b : Fin m) :
    ContDiff ℝ 2 fun y => wave c ρ ψ h y a b := by
  have hc : ContDiff ℝ 2 (chart c ρ) := by unfold chart; fun_prop
  exact (contDiff_const.mul (hψ.comp hc)).mul ((hh a b).comp hc)

private lemma jet_flux_path {X : Point m → Arr m} {x : Point m}
    (hG : ∀ a b, ContDiff ℝ 2 fun z => G z a b) (hx : (G x).det ≠ 0)
    (hX : ∀ β a b, DifferentiableAt ℝ (fun z => X z β a b) x)
    (α : Fin m) (U : Arr m) :
    HasDerivAt (fun t : ℝ => Cform (G (x + t • Pi.single α 1)) U
      (X (x + t • Pi.single α 1))) (pdv α (fun z => Cform (G z) U (X z)) x) 0 := by
  let X' : Arr m := fun β => Matrix.of fun a b => pdv α (fun z => X z β a b) x
  have h₀ : ((fun t : ℝ => G (x + t • Pi.single α 1)) 0).det ≠ 0 := by simpa using hx
  have hd := hasDerivAt_Cform_arrPath (Wp := fun t : ℝ => X (x + t • Pi.single α 1))
    (W' := X') (hasMatDeriv_g_line (x := x) hG α) h₀ (fun β a b => pdv_path (hX β a b) α) U
  exact hd.congr_deriv hd.deriv.symm

/-- All derivatives entering the two cutoff errors exist along the coordinate lines. -/
theorem error_paths (hG : ∀ a b, ContDiff ℝ 2 fun z => G z a b)
    (hh : ∀ a b, ContDiff ℝ 2 fun z => h z a b) (hψ : ContDiff ℝ 2 ψ)
    {x : Point m} (hx : (G x).det ≠ 0) (α : Fin m) (E : Fin m × Fin m) :
    HasDerivAt (fun t : ℝ => coordFlux G h α E (x + t • Pi.single α 1))
      (pdv α (coordFlux G h α E) x) 0 ∧
    HasDerivAt (fun t : ℝ => cutFlux G h ψ α E (x + t • Pi.single α 1))
      (pdv α (cutFlux G h ψ α E) x) 0 := by
  refine ⟨jet_flux_path (X := dgF h) hG hx (fun β a b =>
    differentiable_pdv (hh a b) β x) α _, jet_flux_path (X := cutJet ψ h) hG hx
    (fun β a b => ?_) α _⟩
  exact (differentiable_pdv hψ β x).mul ((hh a b).differentiable (by norm_num) x)

/-- The original coefficient and the cut field give the same flux as the
rescaled field in the pulled-back coefficient. -/
theorem flux_split (hr : 0 < ρ) (hψ : ContDiff ℝ 2 ψ)
    (hh : ∀ a b, ContDiff ℝ 2 fun x => h x a b) (c : Point m) (G : Field m)
    (α : Fin m) (E : Fin m × Fin m) (y : Point m) :
    coordFlux (G ∘ chart c ρ) (wave c ρ ψ h) α E y =
      ψ (chart c ρ y) * coordFlux G h α E (chart c ρ y) + cutFlux G h ψ α E (chart c ρ y) := by
  rw [coordFlux, wave_jet hr hψ hh, Cform_add_right, Cform_smul_right]
  rfl

/-- Exact rescaled divergence, with no symmetry or field equation required. -/
theorem div_split (hr : 0 < ρ) (hψ : ContDiff ℝ 2 ψ)
    (hG : ∀ a b, ContDiff ℝ 2 fun z => G z a b) (hh : ∀ a b, ContDiff ℝ 2 fun z => h z a b)
    {y : Point m} (hx : (G (chart c ρ y)).det ≠ 0) (E : Fin m × Fin m) :
    coordDiv (G ∘ chart c ρ) (wave c ρ ψ h) E y =
      ρ * (ψ (chart c ρ y) * coordDiv G h E (chart c ρ y) +
        cutoffError G h ψ E (chart c ρ y)) := by
  rw [coordDiv, coordDiv, cutoffError, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  obtain ⟨hf, he⟩ := error_paths hG hh hψ hx α E
  have hq := pdv_path (hψ.differentiable (by norm_num) (chart c ρ y)) α
  have hd := rescale_path (f := fun z => ψ z * coordFlux G h α E z + cutFlux G h ψ α E z)
    ((hq.fun_mul hf).fun_add he)
  change deriv (fun t : ℝ => coordFlux (G ∘ chart c ρ)
    (wave c ρ ψ h) α E (y + t • Pi.single α 1)) 0 = _
  simp_rw [flux_split hr hψ hh c G α E]
  rw [hd.deriv]
  simp only [zero_smul, add_zero]
  ring

/-- Where the original cutoff vanishes in a neighborhood, the gradient also vanishes. -/
theorem wave_jet_zero (hr : 0 < ρ) (hψ : ContDiff ℝ 2 ψ)
    (hh : ∀ a b, ContDiff ℝ 2 fun x => h x a b) {y : Point m}
    (ho : chart c ρ y ∉ tsupport ψ) : dgF (wave c ρ ψ h) y = 0 := by
  have hz : ψ (chart c ρ y) = 0 := (notMem_tsupport_iff_eventuallyEq.mp ho).eq_of_nhds
  rw [wave_jet hr hψ hh, hz, zero_smul, zero_add]
  funext β
  simp only [cutJet, pdv_eq_fderiv (hψ.differentiable (by norm_num) (chart c ρ y)),
    fderiv_of_notMem_tsupport ℝ ho, zero_apply, zero_smul, Pi.zero_apply]

variable [NeZero m]

/-- The outer cutoff blends bilinear forms. It preserves the paired symmetry even
when the first and second derivative indices cannot be interchanged alone. -/
def coefficient (b : LorentzMetric m) (c : Point m) (ρ : ℝ) (θ : Point m → ℝ) (G : Field m)
    (y : Point m) (U V : Arr m) : ℝ :=
  Cform b.mat U V + θ y * (Cform (G (chart c ρ y)) U V - Cform b.mat U V)

theorem coefficient_pair_symm (b : LorentzMetric m) (c : Point m) (ρ : ℝ) (θ : Point m → ℝ)
    (G : Field m) (y : Point m) (U V : Arr m) :
    coefficient b c ρ θ G y U V = coefficient b c ρ θ G y V U := by
  unfold coefficient
  rw [Cform_comm b.mat U V, Cform_comm (G _) U V]

theorem coefficient_off (b : LorentzMetric m) (c : Point m) (ρ : ℝ) {θ : Point m → ℝ}
    (G : Field m) {y : Point m} (ho : θ y = 0) :
    coefficient b c ρ θ G y = Cform b.mat := by
  funext U V
  simp [coefficient, ho]

/-- Flux and divergence for a variable field of forms on gradient arrays. -/
def flux (C : Point m → Arr m → Arr m → ℝ) (w : Field m) (α : Fin m) (E : Fin m × Fin m)
    (y : Point m) : ℝ := C y (unitArr α E.1 E.2) (dgF w y)

def divergence (C : Point m → Arr m → Arr m → ℝ) (w : Field m) (E : Fin m × Fin m)
    (y : Point m) : ℝ := ∑ α, pdv α (flux C w α E) y

variable {θ : Point m → ℝ}

omit [NeZero m] in
private lemma Cform_zero (A : Mat m) (U : Arr m) : Cform A U 0 = 0 := by
  simpa using Cform_smul_right A 0 U 0

/-- The two fluxes agree as functions, so the modification creates no distribution
on the boundary of the support. -/
theorem flux_eq (b : LorentzMetric m) (hr : 0 < ρ) (hψ : ContDiff ℝ 2 ψ)
    (hh : ∀ a b, ContDiff ℝ 2 fun x => h x a b)
    (hθ : ∀ y, chart c ρ y ∈ tsupport ψ → θ y = 1)
    (G : Field m) (α : Fin m) (E : Fin m × Fin m) :
    flux (coefficient b c ρ θ G) (wave c ρ ψ h) α E =
      coordFlux (G ∘ chart c ρ) (wave c ρ ψ h) α E := by
  funext y
  by_cases hy : chart c ρ y ∈ tsupport ψ
  · simp [flux, coefficient, hθ y hy, coordFlux]
  · simp [flux, coefficient, wave_jet_zero hr hψ hh hy, Cform_zero, coordFlux]

/-- Each derivative in the modified divergence is a classical derivative. -/
theorem flux_differentiable (b : LorentzMetric m) (hr : 0 < ρ) (hψ : ContDiff ℝ 2 ψ)
    (hh : ∀ a b, ContDiff ℝ 2 fun x => h x a b)
    (hθ : ∀ y, chart c ρ y ∈ tsupport ψ → θ y = 1)
    (hG : ∀ a b, ContDiff ℝ 2 fun z => G z a b) {y : Point m}
    (hx : (G (chart c ρ y)).det ≠ 0) (α : Fin m) (E : Fin m × Fin m) :
    DifferentiableAt ℝ (fun t : ℝ => flux (coefficient b c ρ θ G)
      (wave c ρ ψ h) α E (y + t • Pi.single α 1)) 0 := by
  rw [flux_eq b hr hψ hh hθ G α E]
  have hc : ContDiff ℝ 2 (chart c ρ) := by unfold chart; fun_prop
  have hG' : ∀ i j, ContDiff ℝ 2 fun z => (G ∘ chart c ρ) z i j :=
    fun i j => (hG i j).comp hc
  exact (jet_flux_path (X := dgF (wave c ρ ψ h)) (x := y) hG' hx (fun β i j =>
    differentiable_pdv (wave_regular hψ hh c ρ i j) β y) α (unitArr α E.1 E.2)).differentiableAt

/-- **The rescaled vacuum equation (M9).** On symmetric variations the equation
holds for every scale, with arbitrary frozen Lorentzian metric. Neither the
divergence equation nor the force is supplied independently of the metrics. -/
theorem vacuum_M9 (b : LorentzMetric m) (hr : 0 < ρ) (hψ : ContDiff ℝ 2 ψ)
    (hg : ∀ a b, ContDiff ℝ 2 fun x => g x a b)
    (hh : ∀ a b, ContDiff ℝ 2 fun x => h x a b)
    (hsym : ∀ x, IsSymmM ((g + h) x))
    (hθ : ∀ y, chart c ρ y ∈ tsupport ψ → θ y = 1)
    {y : Point m} (hx : ((g + h) (chart c ρ y)).det ≠ 0)
    (hRic : ∀ i j, RicF (g + h) (chart c ρ y) i j = 0) (i j : Fin m) :
    let C := coefficient b c ρ θ (g + h)
    let w := wave c ρ ψ h
    divergence C w (i, j) y + divergence C w (j, i) y =
      force c ρ g h ψ (i, j) y + force c ρ g h ψ (j, i) y := by
  have hG := contDiff_add_entries hg hh
  have hD : ∀ E, divergence (coefficient b c ρ θ (g + h)) (wave c ρ ψ h) E y =
      ρ * (ψ (chart c ρ y) * coordDiv (g + h) h E (chart c ρ y) +
        cutoffError (g + h) h ψ E (chart c ρ y)) := by
    intro E
    rw [← div_split hr hψ hG hh hx E]
    simp only [divergence, coordDiv, flux_eq b hr hψ hh hθ]
  have hVac := coord_vacuum_implies_coordEL_symm_zero hG hsym hx hRic i j
  rw [coordEL_add_eq hg hh hx, coordEL_add_eq hg hh hx] at hVac
  simp only [hD, force]
  linear_combination -(ρ * ψ (chart c ρ y)) * hVac

end VacuumTransport.Microlocal.Rescaling

namespace VacuumTransport.Microlocal.VacuumSequence.Family

open Rescaling

variable {m : ℕ} [NeZero m] (S : Family m)

/-- The input to the constant-background argument is the rescaled, cut-off
metric difference from the same vacuum family. -/
theorem localized_vacuum_M9 (k : ℕ) (b : LorentzMetric m) (c : Point m) {ρ : ℝ}
    (hr : 0 < ρ) {ψ θ : Point m → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hθ : ∀ y, Rescaling.chart c ρ y ∈ tsupport ψ → θ y = 1)
    (y : Point m) (i j : Fin m) :
    let C := coefficient b c ρ θ (VacuumSequence.chart (S.G k))
    let w := wave c ρ ψ (S.H k)
    divergence C w (i, j) y + divergence C w (j, i) y =
      force c ρ (VacuumSequence.chart S.g) (S.H k) ψ (i, j) y +
      force c ρ (VacuumSequence.chart S.g) (S.H k) ψ (j, i) y := by
  have e : VacuumSequence.chart S.g + S.H k = VacuumSequence.chart (S.G k) := by
    rw [H, add_sub_cancel]
  have he := vacuum_M9 b hr hψ S.reg.two (S.regH k).two
    (by rw [e]; exact chart_symm _) hθ (y := y)
    (by rw [e]; exact chart_det _ _) (by rw [e]; exact S.vacuum k _) i j
  rw [e] at he
  exact he

end VacuumTransport.Microlocal.VacuumSequence.Family
