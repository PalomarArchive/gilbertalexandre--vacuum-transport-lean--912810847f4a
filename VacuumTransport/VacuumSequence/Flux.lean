module

public import VacuumTransport.VacuumSequence.Probe

/-!
# Integrated divergence equation for a vacuum sequence

Subtract the background flux before taking a divergence. The exact
symmetric Euler–Lagrange identity leaves a forcing involving first
derivatives of the sequence and fixed smooth quantities. In particular
no uniform second derivative estimate is necessary.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Metric FourierTransform
open scoped ENNReal ComplexConjugate SchwartzMap Matrix ContDiff

noncomputable section

namespace VacuumTransport.Microlocal.VacuumSequence

variable {m : ℕ}


open Finset

namespace Cut

variable {ι : Type*} [Fintype ι]

def total (f : ι → Cut m) : Cut m :=
  ⟨fun x => ∑ i, f i x, ContDiff.sum (fun i _ => (f i).smooth),
    HasCompactSupport.intro (isCompact_iUnion fun i => (f i).compact)
      fun _ hx => Finset.sum_eq_zero fun i _ => Cut.zero fun h => hx (Set.mem_iUnion.mpr ⟨i,h⟩)⟩

def sub (f g : Cut m) : Cut m := ⟨fun x => f x - g x, f.smooth.sub g.smooth, f.compact.sub g.compact⟩

abbrev L (χ : Cut m) : L2 m := χ.sch.toLp 2

lemma L_total (f : ι → Cut m) : (total f).L = ∑ i, (f i).L := by
  have hs : (total f).sch = ∑ i, (f i).sch := by
    ext x
    simp only [sum_apply, Cut.sch_apply, total, Complex.ofReal_sum]
  rw [L, hs, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_sum]
  exact sum_congr rfl fun _ _ => SchwartzMap.toLpCLM_apply

lemma L_sub (f g : Cut m) : (f.sub g).L = f.L - g.L := by
  have h : (f.sub g).sch = f.sch - g.sch := by
    ext x
    simp only [Cut.sch_apply, sub, Complex.ofReal_sub, sub_apply]
  rw [L, h, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_sub]
  rfl

lemma L_diff (f : Cut m) (a : Fin m) : (f.diff a).L = (dS f.sch a).toLp 2 := by
  have h : (f.diff a).sch = dS f.sch a := by
    ext x
    rw [Cut.dS_apply]; rfl
  rw [L, h]

end Cut

variable [NeZero m]

lemma flux_components (g : Rm m → LorentzMetric m) (a : Fin m) (P : FI m) (x : Rm m) :
    flux g (chart g) a P x = ∑ Q : FI m, ∑ b,
      symCoefB (g x) a b P Q * dgF (chart g) (coord m x) b Q.1 Q.2 := by
  rw [flux_eq]
  simp only [coordFlux, chart_pull, Prod.swap]
  rw [← C_sym_flux _ _ _ (isSymm_dgF (chart_symm g) (coord m x))]
  ring

namespace Family

variable (S : Family m) {K : Set (Rm m)}

def full (ψ : Cut m) (P : FI m) (k : ℕ) (a : Fin m) : Cut m :=
  ψ.mul ((smooth_flux (S.regG k) (S.regG k) a P).sub (smooth_flux S.reg S.reg a P))

def force (ψ : Cut m) (P : FI m) (k : ℕ) : Cut m :=
  Cut.total fun a => (S.full ψ P k a).diff a

lemma full_apply (ψ : Cut m) (P : FI m) (k : ℕ) (a : Fin m) (x : Rm m) :
    S.full ψ P k a x =
      ψ x * (flux (S.G k) (chart (S.G k)) a P x - flux S.g (chart S.g) a P x) := rfl

lemma full_diff (ψ : Cut m) (P : FI m) (k : ℕ) (a : Fin m) (x : Rm m) :
    D a (S.full ψ P k a) x = S.full (ψ.diff a) P k a x +
      ψ x * (D a (flux (S.G k) (chart (S.G k)) a P) x -
        D a (flux S.g (chart S.g) a P) x) := by
  rw [show (S.full ψ P k a).fn = _ from funext (S.full_apply ψ P k a),
    D_mul ψ.smooth ((smooth_flux (S.regG k) (S.regG k) a P).sub (smooth_flux S.reg S.reg a P)),
    D_sub (smooth_flux (S.regG k) (S.regG k) a P) (smooth_flux S.reg S.reg a P)]
  rfl

lemma force_eq (ψ : Cut m) (P : FI m) (k : ℕ) (x : Rm m) :
    S.force ψ P k x = (∑ a, S.full (ψ.diff a) P k a x) +
      ψ x * (reaction (S.G k) P x - (reaction S.g P x + einstein S.g P x)) := by
  change (∑ a, D a (S.full ψ P k a) x) = _
  simp only [S.full_diff, sum_add_distrib, ← mul_sum, sum_sub_distrib]
  have h1 := first_variation (S.regG k) P x
  have h2 := first_variation S.reg P x
  rw [einstein_vacuum] at h1
  congr 2
  linarith

lemma bound_flux (hK : IsCompact K) (a : Fin m) (P : FI m) :
    S.Bound K 1 (fun k x => flux (S.G k) (chart (S.G k)) a P x) :=
  S.bound_C hK (d := 0) (A := fun _ _ => testArr a P)
    (fun _ _ _ => S.bound_fixed hK continuous_const) (S.bound_U hK)

lemma bound_reaction (hK : IsCompact K) (P : FI m) :
    S.Bound K 2 (fun k x => reaction (S.G k) P x) := by
  simp only [reaction, div_eq_mul_inv]
  exact (S.bound_dC hK (symPart (Eu P)) (S.bound_U hK) (S.bound_U hK)).mul
    (S.bound_fixed hK continuous_const)

lemma bound_full (hK : IsCompact K) (ψ : Cut m) (P : FI m) (a : Fin m) :
    S.Bound K 1 (fun k x => S.full ψ P k a x) :=
  (S.bound_fixed hK ψ.smooth.continuous).mul ((S.bound_flux hK a P).sub
    ((S.bound_fixed hK (smooth_flux S.reg S.reg a P).continuous).up zero_le_one))

theorem bound_force (hK : IsCompact K) (ψ : Cut m) (P : FI m) :
    S.Bound K 2 (fun k x => S.force ψ P k x) := by
  simp only [S.force_eq]
  exact ((Bound.sum fun a => S.bound_full hK (ψ.diff a) P a).up (by decide)).add
    ((S.bound_fixed hK ψ.smooth.continuous).mul ((S.bound_reaction hK P).sub
      ((S.bound_fixed hK ((smooth_reaction S.reg P).add
        (smooth_einstein S.reg P)).continuous).up (by decide))))

lemma force_zero (ψ : Cut m) (P : FI m) (k : ℕ) (x : Rm m) (hx : x ∉ tsupport ψ.fn) :
    S.force ψ P k x = 0 := by
  rw [S.force_eq]
  simp only [S.full_apply, Cut.diff, Cut.D_zero hx, Cut.zero hx, zero_mul, sum_const_zero, add_zero]

/-- The symmetric divergence equation tested against the actual L² angular
probe. The first derivative of the probe is removed by Plancherel. -/
theorem full_pair {σ : Rm m → ℂ} (hσ : Smooth σ) (χ ψ : Cut m) (P Q : FI m) :
    Tendsto (fun k => ∑ a, inner ℂ (S.full ψ P k a).L (fmult (homExt σ)
      ((dS (S.h χ k Q) a).toLp 2))) atTop (𝓝 0) := by
  have ht := (S.probe_pair hσ χ Q ψ.compact (f := S.force ψ P)
    (S.bound_force ψ.compact ψ P) (S.force_zero ψ P)).neg
  rw [neg_zero] at ht
  refine ht.congr fun k => ?_
  change -inner ℂ (Cut.total (fun a => (S.full ψ P k a).diff a)).L _ = _
  rw [Cut.L_total, sum_inner, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [Cut.L_diff]
  exact (fmult_ibp _ _ _ (bdd_homExt hσ.continuous)).symm

end Family
end VacuumTransport.Microlocal.VacuumSequence
