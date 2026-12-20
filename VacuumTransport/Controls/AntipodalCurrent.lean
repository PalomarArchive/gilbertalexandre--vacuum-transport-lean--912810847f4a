module

public import VacuumTransport.Controls.MetricTest

/-!
# A complex point distribution on the four antipodal lobes

The domain requires four derivatives of the contracted germ. Every
smooth angular tensor test qualifies. The test from the metric
derivative has nonzero imaginary pairing.
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix
open scoped ContDiff

namespace VacuumTransport.Control3

open scoped ComplexConjugate


abbrev TensorTest := Cov 4 → Cov 4 → Mat 4 → Mat 4 → Mat 4 → ℂ

def lobes : TensorTest →ₗ[ℂ] Plane → ℂ where
  toFun Φ z := Φ (low z) north (wave z) plus plus + Φ (low z) (-north) (wave z) plus plus -
    Φ (-low z) north (wave z) plus plus - Φ (-low z) (-north) (wave z) plus plus
  map_add' f g := by ext z; simp only [Pi.add_apply]; abel
  map_smul' a f := by
    funext z
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

def tests : Submodule ℂ TensorTest where
  carrier := {Φ | ContDiffAt ℝ 4 (lobes Φ) 0}
  zero_mem' := by simp [show (0 : Plane → ℂ) = fun _ => 0 from rfl]; exact contDiffAt_const
  add_mem' {x y} hx hy := by
    change ContDiffAt ℝ 4 (lobes (x + y)) 0
    rw [map_add]
    exact ContDiffAt.add hx hy
  smul_mem' a x hx := by
    change ContDiffAt ℝ 4 (lobes (a • x)) 0
    rw [map_smul]
    exact contDiffAt_const.smul hx

def current : tests →ₗ[ℂ] ℂ where
  toFun Φ := Complex.I / 4 * harmonic (lobes Φ.val)
  map_add' f g := by
    simp only [Submodule.coe_add,map_add,harmonic_add (f.property : ContDiffAt ℝ 4 _ _)
      (g.property : ContDiffAt ℝ 4 _ _),mul_add]
  map_smul' a f := by
    simp only [Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply,
      harmonic_smul a (f.property : ContDiffAt ℝ 4 _ _),smul_eq_mul]
    ring

lemma current_apply (Φ : tests) : current Φ = Complex.I / 4 * harmonic (lobes Φ.val) := rfl

theorem order_four (Φ : tests) :
    ‖current Φ‖ ≤ 5/4 * ‖iteratedFDeriv ℝ 4 (lobes Φ.val) 0‖ := by
  rw [current_apply,norm_mul,norm_div,Complex.norm_I]
  norm_num
  linarith [harmonic_bound (lobes Φ.val)]

theorem localized {Φ Ψ : tests} (h : lobes Φ.val =ᶠ[𝓝 0] lobes Ψ.val) :
    current Φ = current Ψ := by rw [current_apply,current_apply,harmonic_congr h]

def reflect (Φ : TensorTest) : TensorTest := fun e n A B C => conj (Φ (-e) (-n) A B C)
def exchange (Φ : TensorTest) : TensorTest := fun e n A B C => Φ e (-n) A C B

lemma lobes_exchange (Φ : TensorTest) : lobes (exchange Φ) = lobes Φ := by
  funext z
  simp only [lobes,LinearMap.coe_mk,AddHom.coe_mk,exchange,neg_neg]
  abel

lemma lobes_reflect (Φ : TensorTest) :
    lobes (reflect Φ) = -(Complex.conjLIE.toContinuousLinearEquiv ∘ lobes Φ) := by
  funext z
  change _ = -conj (lobes Φ z)
  simp only [lobes,LinearMap.coe_mk,AddHom.coe_mk,reflect,neg_neg,map_sub,map_add]
  abel

theorem symmetry (Φ : tests) : exchange Φ.val ∈ tests ∧
    ∀ h : exchange Φ.val ∈ tests, current ⟨_,h⟩ = current Φ := by
  constructor
  · change ContDiffAt ℝ 4 (lobes (exchange Φ.val)) 0
    rw [lobes_exchange]
    exact Φ.property
  · exact fun _ => localized (EventuallyEq.of_eq (lobes_exchange Φ.val))

lemma harmonic_conj (f : Plane → ℂ) :
    harmonic (Complex.conjLIE.toContinuousLinearEquiv ∘ f) = conj (harmonic f) := by
  generalize h : Complex.conjLIE.toContinuousLinearEquiv = L
  change _ = Complex.conjLIE.toContinuousLinearEquiv (harmonic f)
  rw [h]
  simp only [harmonic,rayJet,ContinuousLinearEquiv.iteratedFDeriv_comp_left,
    map_sub,map_add,map_smul]
  rfl

theorem reality (Φ : tests) : reflect Φ.val ∈ tests ∧
    ∀ h : reflect Φ.val ∈ tests, current ⟨_,h⟩ = conj (current Φ) := by
  have hf : ContDiffAt ℝ 4 (Complex.conjLIE.toContinuousLinearEquiv ∘ lobes Φ.val) 0 :=
    Complex.conjLIE.toContinuousLinearEquiv.contDiff.contDiffAt.comp 0 Φ.property
  constructor
  · change ContDiffAt ℝ 4 (lobes (reflect Φ.val)) 0
    rw [lobes_reflect]
    exact hf.neg
  intro h
  rw [current_apply,current_apply]
  dsimp only
  rw [lobes_reflect,← neg_one_smul ℂ _,harmonic_smul _ hf,harmonic_conj]
  simp [show conj (4:ℂ) = 4 by rw [map_ofNat]]
  ring

def obstruction : TensorTest := fun e n A B C => principalTest e n A B C

lemma quartic : lobes obstruction =ᶠ[𝓝 0] fun z => anisotropy z ^ 2 • (2 : ℂ) := by
  filter_upwards [inside] with z hz
  simp only [lobes,LinearMap.coe_mk,AddHom.coe_mk,obstruction,test_north,test_south,
    odd_antipode,odd_low hz,Complex.real_smul]
  push_cast
  ring

theorem admissible : obstruction ∈ tests := by
  change ContDiffAt ℝ 4 (lobes obstruction) 0
  exact (show ContDiffAt ℝ 4 (fun z => anisotropy z ^ 2 • (2 : ℂ)) 0 by
    unfold anisotropy
    fun_prop).congr_of_eventuallyEq quartic

theorem nonvanishing : current ⟨obstruction,admissible⟩ = 48 * Complex.I := by
  rw [current_apply]
  dsimp only
  rw [harmonic_congr quartic,harmonic_anisotropy,Complex.real_smul]
  push_cast
  ring

end VacuumTransport.Control3

end
