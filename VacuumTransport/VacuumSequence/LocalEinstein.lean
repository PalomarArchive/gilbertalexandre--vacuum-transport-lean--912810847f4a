module

public import VacuumTransport.VacuumSequence.Defect

/-!
# Locality of the coordinate Einstein tensor

Agreement of the metric on a neighborhood determines both the Ricci
tensor and the Einstein density there. The calculation uses the actual
coordinate derivatives in the action.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Set

variable {x : Fin m → ℝ} {g h : Field m}

lemma pdv_eq_of_eq_near {u v : (Fin m → ℝ) → ℝ} (he : u =ᶠ[𝓝 x] v) (r : Fin m) :
    pdv r u x = pdv r v x := by
  have ht : Tendsto (fun t : ℝ => x + t • Pi.single r 1) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • Pi.single r 1) := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto 0
  exact (he.comp_tendsto ht).deriv_eq

lemma dgF_eq_of_eq_near (he : g =ᶠ[𝓝 x] h) : dgF g x = dgF h x := by
  funext r i j
  exact pdv_eq_of_eq_near (u := fun y => g y i j) (v := fun y => h y i j)
    (he.mono fun _ h' => congrArg (fun A : Mat m => A i j) h') r

lemma chr_eq_of_eq_near (he : g =ᶠ[𝓝 x] h) :
    ChrF g x = ChrF h x := by
  funext a b c
  rw [ChrF, ChrF, GF, GF, he.eq_of_nhds, dgF_eq_of_eq_near he]

lemma ric_eq_of_eq_near (he : g =ᶠ[𝓝 x] h) :
    RicF g x = RicF h x := by
  have hc : ∀ᶠ y in 𝓝 x, ChrF g y = ChrF h y := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    exact chr_eq_of_eq_near hy
  have hd : ∀ r i j k, pdv r (fun y => ChrF g y i j k) x =
      pdv r (fun y => ChrF h y i j k) x := fun r i j k =>
    pdv_eq_of_eq_near (hc.mono fun _ h' => congrFun (congrFun (congrFun h' i) j) k) r
  funext i j
  simp only [RicF, hd, chr_eq_of_eq_near he]

lemma ein_eq_of_eq_near (he : g =ᶠ[𝓝 x] h) :
    EinUpF g x = EinUpF h x := by
  funext i j
  simp only [EinUpF, EinF, scalF, GF, he.eq_of_nhds, ric_eq_of_eq_near he]

variable [NeZero m]

lemma chart_eq_near {G H : Rm m → LorentzMetric m} {U : Set (Rm m)}
    (ho : IsOpen U) (he : EqOn G H U) (hx : (coord m).symm x ∈ U) :
    chart G =ᶠ[𝓝 x] chart H := by
  filter_upwards [((coord m).symm.continuous.tendsto x) (ho.mem_nhds hx)] with y hy
  exact congrArg LorentzMetric.mat (he hy)

def einDensity (G : Rm m → LorentzMetric m) (v : Rm m → Mat m) (y : Fin m → ℝ) :=
  (∑ a, ∑ b, EinUpF (chart G) y a b * v ((coord m).symm y) a b) * jF (chart G) y

def stressDensity (G : Rm m → LorentzMetric m) (v : Rm m → Mat m) (z : Xs m) :=
  -dqMetric_g (G z.1) (v z.1) (cv (z.2 : Rm m))

lemma einDensity_zero (G : Rm m → LorentzMetric m) {v : Rm m → Mat m}
    (hv : v ((coord m).symm x) = 0) : einDensity G v x = 0 := by
  simp only [einDensity, hv, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul]

lemma stressDensity_zero (G : Rm m → LorentzMetric m) {v : Rm m → Mat m}
    {z : Xs m} (hv : v z.1 = 0) : stressDensity G v z = 0 := by
  simp [stressDensity, hv, dqMetric_g, bdot_g, contr_g]

lemma stressDensity_support (G : Rm m → LorentzMetric m) {v : Rm m → Mat m}
    {U : Set (Rm m)} (hu : tsupport v ⊆ U) :
    Function.support (stressDensity G v) ⊆ Prod.fst ⁻¹' U :=
  fun z hz => hu (subset_tsupport _ (show v z.1 ≠ 0 from fun h => hz (stressDensity_zero G h)))

lemma einDensity_eq {G H : Rm m → LorentzMetric m} {v : Rm m → Mat m} {U : Set (Rm m)}
    (ho : IsOpen U) (he : EqOn G H U) (hu : tsupport v ⊆ U) :
    einDensity G v = einDensity H v := by
  funext y
  by_cases hy : (coord m).symm y ∈ tsupport v
  · have hg := chart_eq_near ho he (hu hy)
    simp only [einDensity, jF, hg.eq_of_nhds, ein_eq_of_eq_near hg]
  · rw [einDensity_zero G (image_eq_zero_of_notMem_tsupport hy),
      einDensity_zero H (image_eq_zero_of_notMem_tsupport hy)]

lemma stressDensity_eq {G H : Rm m → LorentzMetric m} {v : Rm m → Mat m} {U : Set (Rm m)}
    (he : EqOn G H U) (hu : tsupport v ⊆ U) :
    stressDensity G v = stressDensity H v := by
  funext z
  by_cases hz : z.1 ∈ tsupport v
  · rw [stressDensity, stressDensity, he (hu hz)]
  · rw [stressDensity_zero G (image_eq_zero_of_notMem_tsupport hz),
      stressDensity_zero H (image_eq_zero_of_notMem_tsupport hz)]


lemma einDensity_smul (G : Rm m → LorentzMetric m) (v : Rm m → Mat m)
    (b : Rm m → ℝ) (y : Fin m → ℝ) :
    einDensity G (b • v) y = b ((coord m).symm y) * einDensity G v y := by
  simp only [einDensity, show b • v = fun x => b x • v x from rfl, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma stressDensity_smul (G : Rm m → LorentzMetric m) (v : Rm m → Mat m)
    (b : Rm m → ℝ) (z : Xs m) :
    stressDensity G (b • v) z = b z.1 * stressDensity G v z := by
  simp only [stressDensity, show b • v = fun x => b x • v x from rfl, dqMetric_g, bdot_g, contr_g,
    contrI_smul_left, bdotI_smul_left, neg_neg]

lemma integrable_congr_on {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {U : Set X}
    (he : μ.restrict U = ν.restrict U) {f : X → ℝ} (hs : Function.support f ⊆ U)
    (h : Integrable f ν) : Integrable f μ := by
  rw [← integrableOn_iff_integrable_of_support_subset hs, IntegrableOn, he]
  exact h.integrableOn

lemma integral_congr_on {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {U : Set X}
    (he : μ.restrict U = ν.restrict U) {f : X → ℝ} (hs : Function.support f ⊆ U) :
    (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
  have hz : ∀ x ∉ U, f x = 0 := fun _ hx => not_not.mp (fun h => hx (hs h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, he,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

end VacuumTransport.Microlocal.VacuumSequence
