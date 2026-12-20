module

public import VacuumTransport.VacuumSequence.Tile
public import VacuumTransport.HarmonicAnalysis.PrincipalSymbol
public import VacuumTransport.HarmonicAnalysis.MixedM19

/-!
# The mixed system on an actual vacuum tile

The Fourier-space forcing is the divergence of a Schwartz flux. On a tile it
equals the symmetric component of the rescaled physical source. The contraction
is on symmetric inputs throughout, since the vacuum equations supply the
symmetric first variation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Finset
open scoped ContDiff ENNReal SchwartzMap

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ} [NeZero m]
local notation "E" => Rm m
local notation "J" => (Fin m × FI m)

namespace Tile

variable (T : Tile m) (ζ : Cut m) (S : Family m) (k : ℕ)

abbrev ψ := pull (T.test ζ).fn

omit [NeZero m] in
lemma smooth_ψ : Smooth (T.ψ ζ) := (T.test ζ).smooth.comp (coord m).symm.contDiff

/-- Physical field in rescaled coordinates. -/
abbrev field := Rescaling.wave (coord m T.center) T.radius (T.ψ ζ) (S.H k)

lemma field_symmetric (z : Rescaling.Point m) : IsSymmM (T.field ζ S k z) := by
  intro i j
  rw [field, Rescaling.wave, Matrix.smul_apply, Matrix.smul_apply, S.H_symm k _ i j]

lemma smooth_field : Reg (T.field ζ S k) := by
  have ht : Smooth (Rescaling.chart (coord m T.center) T.radius) := by
    unfold Smooth Rescaling.chart; fun_prop
  intro i j
  exact (contDiff_const.mul ((T.smooth_ψ ζ).comp ht)).mul (((S.regH k) i j).comp ht)

lemma field_apply (P : FI m) (y : E) :
    T.field ζ S k (coord m y) P.1 P.2 =
      T.radius⁻¹ * (CubicGrid.profile y * ζ (T.phys y)) * S.H k (coord m (T.phys y)) P.1 P.2 := by
  rw [field, Rescaling.wave, ← T.coord_phys, Matrix.smul_apply, smul_eq_mul,
    ψ, pull, ContinuousLinearEquiv.symm_apply_apply, T.test_phys]

lemma field_zero (P : FI m) {y : E} (hy : y ∉ box m 1) :
    T.field ζ S k (coord m y) P.1 P.2 = 0 := by
  rw [T.field_apply]
  have h : CubicGrid.profile y = 0 := by
    by_contra he
    exact hy (profile_box (subset_closure he))
  rw [h, zero_mul, mul_zero, zero_mul]

def component (P : FI m) : Cut m where
  fn y := T.field ζ S k (coord m y) P.1 P.2
  smooth := (T.smooth_field ζ S k).pull _ _
  compact := HasCompactSupport.intro (compact_box _ 1) fun _ hy => T.field_zero ζ S k P hy

/-- These are the fields used in the multiplier bounds. -/
def w (P : FI m) : 𝓢(E, ℂ) := (T.component ζ S k P).sch

lemma w_apply (P : FI m) (y : E) : T.w ζ S k P y =
    (T.field ζ S k (coord m y) P.1 P.2 : ℂ) := rfl

lemma w_symmetric (a b : Fin m) : T.w ζ S k (a,b) = T.w ζ S k (b,a) := by
  ext1 y
  exact congrArg Complex.ofReal (T.field_symmetric ζ S k _ a b)

lemma w_support (P : FI m) : tsupport (⇑(T.w ζ S k P)) ⊆ box m 1 := by
  refine closure_minimal ?_ (compact_box _ _).isClosed
  intro y hy
  by_contra he
  apply hy
  rw [T.w_apply, T.field_zero ζ S k P he, Complex.ofReal_zero]

lemma w_dj (P : FI m) (a : Fin m) (y : E) :
    dj a (T.w ζ S k P) y = (dgF (T.field ζ S k) (coord m y) a P.1 P.2 : ℂ) := by
  change dS (T.component ζ S k P).sch a y = _
  rw [Cut.dS_apply]
  exact congrArg Complex.ofReal (D_coord (T.smooth_field ζ S k P.1 P.2) a y)

variable (b : LorentzMetric m)

def delta (i j : J) (y : E) : ℝ :=
  symCoefB (S.G k (T.phys y)) i.1 j.1 i.2 j.2 - symCoefB b i.1 j.1 i.2 j.2

lemma delta_smooth (i j : J) : Smooth (T.delta S k b i j) :=
  ((smooth_symCoefB (S.smooth_G k) i.1 j.1 i.2 j.2).comp T.smooth_phys).sub contDiff_const

def perturbation (i j : J) : Cut m :=
  (outer m).mul (T.delta_smooth S k b i j)

def B (i j : J) : 𝓢(E, ℂ) := (T.perturbation S k b i j).sch

lemma B_apply (i j : J) (y : E) : T.B S k b i j y =
    Complex.ofReal ((outer m).fn y * T.delta S k b i j y) := rfl

lemma B_symmetric (i j : J) : T.B S k b i j = T.B S k b j i := by
  have he (g : LorentzMetric m) :
      symCoefB g i.1 j.1 i.2 j.2 = symCoefB g j.1 i.1 j.2 i.2 := by
    unfold symCoefB
    exact BformI_symm _ _ _ g.inv_symM _ _
  ext1 y
  simp only [B_apply, delta, he]

abbrev coeff := Rescaling.coefficient b (coord m T.center) T.radius (pull (outer m).fn)
  (chart (S.G k))

abbrev Cflux (a : Fin m) (P : FI m) :=
  Rescaling.flux (T.coeff S k b) (T.field ζ S k) a P

lemma flux_average (a : Fin m) (P : FI m) (y : E) :
    (T.Cflux ζ S k b a P (coord m y) + T.Cflux ζ S k b a P.swap (coord m y)) / 2 =
    ∑ j : J, (symCoefB b a j.1 P j.2 + (outer m).fn y * T.delta S k b (a,P) j y) *
      dgF (T.field ζ S k) (coord m y) j.1 j.2.1 j.2.2 := by
  let Y := dgF (T.field ζ S k) (coord m y)
  have hY (c : Fin m) : IsSymmM (Y c) := isSymm_dgF (T.field_symmetric ζ S k) _ _
  let U := unitArr a P.1 P.2
  let V := unitArr a P.2 P.1
  let q := S.G k (T.phys y)
  have h (r : LorentzMetric m) : (Cform r.mat U Y + Cform r.mat V Y) / 2 =
      ∑ Q : FI m, ∑ c, symCoefB r a c P Q * Y c Q.1 Q.2 := C_sym_flux r a P hY
  simp only [Cflux, Rescaling.flux, coeff, Rescaling.coefficient, ← T.coord_phys,
    chart_pull, pull, ContinuousLinearEquiv.symm_apply_apply, Prod.fst_swap, Prod.snd_swap]
  calc
    _ = (Cform b.mat U Y + Cform b.mat V Y) / 2 + (outer m).fn y *
        ((Cform q.mat U Y + Cform q.mat V Y) / 2 -
        (Cform b.mat U Y + Cform b.mat V Y) / 2) := by
      dsimp only [q, U, V, Y]
      ring
    _ = _ := by
      rw [h, h]
      conv_rhs => rw [Fintype.sum_prod_type, sum_comm]
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun Q _ => sum_congr rfl fun c _ => ?_
      dsimp only [delta, q, Y]
      ring

abbrev matFlux (a : Fin m) (P : FI m) : 𝓢(E, ℂ) :=
  ∑ j, Mixed.flux (Principal.frozen b) (T.B S k b) (T.w ζ S k) (a,P) j

lemma matFlux_apply (a : Fin m) (P : FI m) (y : E) :
    T.matFlux ζ S k b a P y = (((T.Cflux ζ S k b a P (coord m y) +
        T.Cflux ζ S k b a P.swap (coord m y)) / 2 : ℝ) : ℂ) := by
  rw [T.flux_average, matFlux, sum_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Mixed.flux, Mixed.slope, Principal.frozen, add_apply,
    smul_apply, smul_eq_mul, smul2_apply, B_apply, w_dj,
    Complex.ofReal_mul, Complex.ofReal_add, add_mul]

lemma divergence_component (a : Fin m) (P : FI m) (y : E) :
    dj a (T.matFlux ζ S k b a P) y = Complex.ofReal
      ((pdv a (T.Cflux ζ S k b a P) (coord m y) +
        pdv a (T.Cflux ζ S k b a P.swap) (coord m y)) / 2) := by
  have hd (Q : FI m) :
      HasDerivAt (fun t : ℝ => T.Cflux ζ S k b a Q (coord m y + t • Pi.single a 1))
        (pdv a (T.Cflux ζ S k b a Q) (coord m y)) 0 :=
    (Rescaling.flux_differentiable b T.pos ((T.smooth_ψ ζ).of_le (by norm_num))
      (S.regH k).two (T.plateau ζ) (S.regG k).two (chart_det (S.G k) _) a Q).hasDerivAt
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    (((hd P).fun_add (hd P.swap)).div_const 2)
  have hu : HasDerivAt (fun t : ℝ => T.matFlux ζ S k b a P (y + t • ev a))
      (dj a (T.matFlux ζ S k b a P) y) 0 :=
    ((T.matFlux ζ S k b a P).differentiable y).hasFDerivAt.hasLineDerivAt (ev a)
  apply hu.unique
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [T.matFlux_apply, map_add, map_smul]
  rfl

/-- The right-hand side of the analytic system is the actual symmetric force
from the vacuum equation, for every component and at every scale. -/
theorem forcing_eq (P : FI m) (y : E) :
    Mixed.forcing (Principal.frozen b) (T.B S k b) (T.w ζ S k) P y =
    Complex.ofReal ((Rescaling.force (coord m T.center) T.radius
      (chart S.g) (S.H k) (T.ψ ζ) P (coord m y) +
      Rescaling.force (coord m T.center) T.radius
      (chart S.g) (S.H k) (T.ψ ζ) P.swap (coord m y)) / 2) := by
  have h := S.localized_vacuum_M9 k b (coord m T.center) T.pos
    ((T.smooth_ψ ζ).of_le (by norm_num)) (T.plateau ζ) (coord m y) P.1 P.2
  change Rescaling.divergence (T.coeff S k b) (T.field ζ S k) P (coord m y) +
    Rescaling.divergence (T.coeff S k b) (T.field ζ S k) P.swap (coord m y) =
    Rescaling.force (coord m T.center) T.radius (chart S.g) (S.H k) (T.ψ ζ) P (coord m y) +
    Rescaling.force (coord m T.center) T.radius (chart S.g) (S.H k) (T.ψ ζ) P.swap (coord m y) at h
  rw [← h, Mixed.forcing, sum_apply, Rescaling.divergence, Rescaling.divergence,
    ← sum_add_distrib, Finset.sum_div, Complex.ofReal_sum]
  exact sum_congr rfl fun a _ => T.divergence_component ζ S k b a P y

end Tile
end VacuumTransport.Microlocal.VacuumSequence
