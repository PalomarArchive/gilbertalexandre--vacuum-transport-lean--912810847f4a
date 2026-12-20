module

public import VacuumTransport.Controls.ControlRelations

/-!
# Growth under one rescaled cap
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix
open scoped ContDiff

namespace VacuumTransport.Control3

open scoped ComplexConjugate


open Control1 (s s_sq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma quartic_line {g : ℝ → E} (hg : ContDiffAt ℝ 4 g 0) :
    iteratedDeriv 4 (fun r : ℝ => r^4 • g r) 0 =
      (24:ℝ) • g 0 := by
  have hf : ContDiffAt ℝ (4 : ℕ) (fun r : ℝ => r^4) 0 := by fun_prop
  have h := iteratedDerivWithin_smul (n := 4) (Set.mem_univ _) uniqueDiffOn_univ
    hf.contDiffWithinAt hg.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at h
  erw [h]
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_pow_zero,Nat.choose,Nat.factorial]

theorem harmonic_quartic {f : Plane → E} (hf : ContDiffAt ℝ 4 f 0) :
    harmonic (fun z => anisotropy z ^ 2 • f z) = (96:ℝ) • f 0 := by
  have ha : ContDiffAt ℝ 4 (fun z => anisotropy z ^ 2 • f z) 0 :=
    (show ContDiffAt ℝ 4 (fun z => anisotropy z ^ 2) 0 by unfold anisotropy; fun_prop).smul hf
  rw [← harmonic_anisotropy (f 0)]
  have he (v : Plane) : rayJet 4 (fun z => anisotropy z ^ 2 • f z) v =
      rayJet 4 (fun z => anisotropy z ^ 2 • f 0) v := by
    rw [rayJet_line ha,rayJet_anisotropy]
    have h (r : ℝ) : (anisotropy (r • v))^2 = r^4 * (anisotropy v)^2 := by
      simp only [anisotropy,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    have hc : ContDiffAt ℝ 4 (fun r : ℝ => f (r • v)) 0 :=
      (show ContDiffAt ℝ 4 f ((0:ℝ) • v) by simpa).comp 0 (by fun_prop)
    simp_rw [h,mul_smul]
    rw [quartic_line (g := fun r => (anisotropy v)^2 • f (r • v)) ((contDiffAt_const (c := anisotropy v ^ 2)).smul hc)]
    simp
  simp only [harmonic,he]

def cut (v : Cov 4) := Real.smoothTransition (2 - 3 * (v ⬝ᵥ v))

lemma smooth_cut : ContDiff ℝ ∞ cut := by
  apply Real.smoothTransition.contDiff.comp
  unfold dotProduct
  fun_prop

lemma cut_vanish {v : Cov 4} (h : 1 ≤ v ⬝ᵥ v) : cut v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cut_zero : cut 0 = 1 := by
  simp [cut]

def planePart (v : Cov 4) : Plane := (v 1/s,v 2/s)
def window (v : Cov 4) := cut v * anisotropy (planePart v)^2

lemma smooth_window : ContDiff ℝ ∞ window :=
  smooth_cut.mul (by unfold anisotropy planePart; fun_prop)

lemma supported {v : Cov 4} (h : 1 ≤ v ⬝ᵥ v) : window v = 0 := by
  rw [window,cut_vanish h,zero_mul]

def zoom (δ : ℝ) (e : Cov 4) : Cov 4 := δ⁻¹ • (e - north)

lemma zoom_minus {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1) :
    1 ≤ zoom δ (-north) ⬝ᵥ zoom δ (-north) := by
  simp only [zoom,smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,
    neg_dotProduct,dotProduct_neg,north_unit,smul_eq_mul]
  field_simp
  nlinarith

def cap (δ : ℝ) : TensorTest := fun e n U V W =>
  ↑(window (zoom δ e) * cut (n - north) * U 1 1 * V 1 1 * W 1 1)

lemma plus_entry : plus 1 1 = 1 := by simp [plus,wave,colA,colB]

lemma zoom_low (δ : ℝ) (z : Plane) :
    anisotropy (planePart (zoom δ (low z))) ^ 2 = anisotropy z ^ 2 / δ ^ 4 := by
  by_cases h : δ = 0
  · simp [h,anisotropy,planePart,zoom]
  simp [anisotropy,planePart,zoom,low,north]
  field_simp [s_ne]

lemma smooth_planePart : ContDiff ℝ ∞ planePart := by unfold planePart; fun_prop

lemma smooth_zoom (δ : ℝ) : ContDiff ℝ ∞ (zoom δ) := by unfold zoom; fun_prop

lemma cut_minus (hδ : 0 < δ) (h : δ ≤ 1) :
    ∀ᶠ z in 𝓝 (0:Plane), cut (zoom δ (-low z)) = 0 := by
  have hl := (smooth_low (z := 0) (by norm_num [rho])).continuousAt
  have hc : ContinuousAt (fun z => zoom δ (-low z)) 0 := (smooth_zoom δ).continuous.continuousAt.comp hl.neg
  have he : ContinuousAt (fun z => zoom δ (-low z) ⬝ᵥ zoom δ (-low z)) 0 := by
    have hc₀ : Continuous (fun e : Cov 4 => e ⬝ᵥ e) := by unfold dotProduct; fun_prop
    exact hc₀.continuousAt.comp hc
  have hh : (2:ℝ)/3 < zoom δ (-low 0) ⬝ᵥ zoom δ (-low 0) :=
    by rw [north_eq_low]; exact lt_of_lt_of_le (by norm_num) (zoom_minus hδ h)
  filter_upwards [he.eventually (lt_mem_nhds hh)] with z hz
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

def envelope (δ : ℝ) (z : Plane) : ℂ :=
  ↑(cut (zoom δ (low z)) * wave z 1 1 / δ ^ 4)

lemma smooth_envelope (δ : ℝ) : ContDiffAt ℝ 4 (envelope δ) 0 := by
  have hh : rho 0 < 1 := by norm_num [rho]
  have hc := smooth_cut.contDiffAt.comp 0 ((smooth_zoom δ).contDiffAt.comp 0 (smooth_low hh))
  have he := smooth_wave hh 1 1
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0
    (((hc.mul he).div_const _).of_le (by simp))

lemma cap_germ {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1) :
    lobes (cap δ) =ᶠ[𝓝 0] fun z => anisotropy z ^ 2 • envelope δ z := by
  have hv : cut (-north - north) = 0 := by
    simpa [zoom] using cut_vanish (zoom_minus zero_lt_one le_rfl)
  filter_upwards [cut_minus hδ h] with z hz
  simp only [lobes,LinearMap.coe_mk,AddHom.coe_mk,cap,window,hv,sub_self,cut_zero,hz,
    plus_entry,zoom_low,envelope,Complex.real_smul]
  push_cast
  ring

theorem cap_admissible {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1) : cap δ ∈ tests := by
  change ContDiffAt ℝ 4 (lobes (cap δ)) 0
  exact ((show ContDiffAt ℝ 4 (fun z => anisotropy z ^ 2) 0 by unfold anisotropy; fun_prop).smul
    (smooth_envelope δ)).congr_of_eventuallyEq (cap_germ hδ h)

theorem cap_pairing {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1) :
    current ⟨cap δ,cap_admissible hδ h⟩ = 24 * Complex.I / (δ:ℂ)^4 := by
  have he : envelope δ 0 = (1:ℂ) / (δ:ℂ)^4 := by
    simp only [envelope,north_eq_low,zoom,sub_self,smul_zero,cut_zero,one_mul,
      show wave 0 1 1 = 1 from plus_entry]
    push_cast
    rfl
  rw [current_apply]
  dsimp only
  rw [harmonic_congr (cap_germ hδ h),harmonic_quartic (smooth_envelope δ),he,Complex.real_smul]
  push_cast
  ring

theorem cap_growth {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ 1) :
    ‖current ⟨cap δ,cap_admissible hδ h⟩‖ = 24 / δ ^ 4 := by
  rw [cap_pairing hδ h,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  norm_num

theorem no_single_cap_bound :
    ¬ ∃ C : ℝ, ∀ δ : ℝ, ∀ hδ : 0 < δ, ∀ h : δ ≤ 1,
      ‖current ⟨cap δ,cap_admissible hδ h⟩‖ ≤ C := by
  rintro ⟨C,hC⟩
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hk : Tendsto (fun δ : ℝ => C * δ ^ 4) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (ht.pow 4)
  have hx : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1 ∧ C * δ ^ 4 < 24 :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      ((ht.eventually (gt_mem_nhds zero_lt_one)).and
        (hk.eventually (gt_mem_nhds (show (0:ℝ) < 24 by norm_num))))
  obtain ⟨δ,h₁,h₂,h₃⟩ := hx.exists
  have hb := hC δ h₁ h₂.le
  rw [cap_growth h₁ h₂.le,div_le_iff₀ (by exact pow_pos h₁ 4)] at hb
  exact h₃.not_ge hb

end VacuumTransport.Control3

end
