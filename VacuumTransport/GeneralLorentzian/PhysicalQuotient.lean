module

public import VacuumTransport.GeneralLorentzian.Null
public import Mathlib.Data.Sym.Card

/-!
# Dimension of the physical polarization space

At a nonzero null covector the symbol equation says precisely that
contraction of the trace-reversed tensor with the raised covector
vanishes. Contraction is onto, and the independent gauge directions
remove a second copy of the covector space.
-/

@[expose] public section

noncomputable section

open Matrix Module

namespace VacuumTransport

namespace PolarizationSpace

set_option maxSynthPendingDepth 7

variable {m : ℕ}

def tensors (m : ℕ) : Submodule ℝ (Mat m) where
  carrier := {U | SymM U}
  zero_mem' := by show SymM (0 : Mat m); intro i j; rfl
  add_mem' := fun h k => SymM.add h k
  smul_mem' := fun r _ h => SymM.smul r h

def entries (m : ℕ) : (Sym2 (Fin m) → ℝ) ≃ₗ[ℝ] tensors m where
  toFun f := ⟨Matrix.of fun i j => f s(i,j),fun i j => congrArg f Sym2.eq_swap⟩
  invFun U := Sym2.lift ⟨U.val,U.property⟩
  left_inv f := by
    funext z
    induction z with
    | _ i j => rfl
  right_inv U := by ext i j; rfl
  map_add' f g := by ext i j; rfl
  map_smul' r f := by ext i j; rfl

lemma finrank_tensors (m : ℕ) : finrank ℝ (tensors m) = m * (m + 1) / 2 := by
  rw [← (entries m).finrank_eq,Module.finrank_pi,Sym2.card,Fintype.card_fin,
    Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm]

theorem sym_injective {ξ : Cov m} (hξ : ξ ≠ 0) : Function.Injective (symI ξ) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
  change ξ i ≠ 0 at hi
  intro u v h
  have he (j : Fin m) : ξ i * u j + u i * ξ j = ξ i * v j + v i * ξ j :=
    congrArg (fun X : Mat m => X i j) h
  have hu : u i = v i := mul_left_cancel₀ hi (by linarith [he i])
  funext j
  exact mul_left_cancel₀ hi (by simpa [hu] using he j)

variable [NeZero m] (b : LorentzMetric m) (ξ : Cov m)

def constraint : tensors m →ₗ[ℝ] Cov m where
  toFun U := contrI b.inv (trRevI b.mat b.inv U.val) ξ
  map_add' U V := by
    simp only [Submodule.coe_add,trRevI,trbI_add,contrI_sub_left,contrI_add_left,
      contrI_smul_left]
    ext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' c U := by
    simp only [Submodule.coe_smul,trRevI,trbI_smul,contrI_sub_left,contrI_smul_left,
      RingHom.id_apply]
    ext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem ricci_null (hq : qb_g b ξ = 0) (U : tensors m) :
    RicI b.inv ξ U.val = (-1/2 : ℝ) • symI ξ (constraint b ξ U) := by
  have hb : contrI b.inv b.mat ξ = ξ := by
    rw [contrI_eq_mulVec ξ b.inv_symM b.mat_symM,mulVec_mulVec,b.mul_inv,one_mulVec]
  change qbI b.inv ξ = 0 at hq
  ext i j
  change _ = ((-1/2 : ℝ) • symI ξ (contrI _ (trRevI _ _ _) ξ)) i j
  simp only [RicI,hq,zero_smul,zero_add,trRevI,contrI_sub_left,contrI_smul_left,hb,
    symI,of_apply,Matrix.smul_apply,Matrix.sub_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    vecMulVec_apply]
  ring

theorem kernel_iff (hm : (m : ℝ) ≠ 2) (hq : qb_g b ξ = 0) (hξ : ξ ≠ 0)
    (U : tensors m) :
    U ∈ LinearMap.ker (constraint b ξ) ↔ Pop_g b ξ U.val = 0 := by
  rw [LinearMap.mem_ker,Pop_g,PopI_eq_zero_iff_RicI _ _ b.inv_symM b.mul_inv b.inv_mul
    hm b.trbI_inv_mat b.jb_ne_zero,ricci_null b ξ hq,
    smul_eq_zero_iff_right (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  exact ⟨fun h => by rw [h,symI_zero_right],fun h =>
    sym_injective hξ (h.trans (symI_zero_right ξ).symm)⟩

theorem onto (hm : (m : ℝ) ≠ 2) (hξ : ξ ≠ 0) :
    Function.Surjective (constraint b ξ) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
  change ξ i ≠ 0 at hi
  let η := b.mat *ᵥ Pi.single i (ξ i)⁻¹
  have hp : bdotI b.inv η ξ = 1 := by
    rw [bdotI_comm _ _ b.inv_symM,bdotI_eq]
    unfold η
    rw [mulVec_mulVec,b.inv_mul,one_mulVec,dotProduct_single,mul_inv_cancel₀ hi]
  intro v
  let W := symI η v - (bdotI b.inv v ξ / 2) • symI η η
  have hs : SymM W := (symI_symM η v).sub ((symI_symM η η).smul _)
  have hr : SymM (trRevInvI b.mat b.inv W) := hs.sub (b.mat_symM.smul _)
  refine ⟨⟨_,hr⟩,?_⟩
  change contrI b.inv (trRevI b.mat b.inv (trRevInvI b.mat b.inv W)) ξ = v
  rw [trRevI_trRevInvI hm b.trbI_inv_mat]
  unfold W
  rw [contrI_sub_left,contrI_smul_left,contrI_symI _ _ _ b.inv_symM,
    contrI_symI _ _ _ b.inv_symM,hp]
  ext j
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def gauge (hm : (m : ℝ) ≠ 2) (hq : qb_g b ξ = 0) (hξ : ξ ≠ 0) :
    Cov m →ₗ[ℝ] LinearMap.ker (constraint b ξ) where
  toFun v := ⟨⟨_,symI_symM ξ v⟩,(kernel_iff b ξ hm hq hξ _).mpr (PopI_gauge _ _ _ b.inv_symM)⟩
  map_add' u v := Subtype.ext (Subtype.ext (symI_add_right ξ u v))
  map_smul' r v := Subtype.ext (Subtype.ext (symI_smul_right ξ v r))

theorem dimension (hm : (m : ℝ) ≠ 2) (hq : qb_g b ξ = 0) (hξ : ξ ≠ 0) :
    finrank ℝ (LinearMap.ker (constraint b ξ) ⧸ LinearMap.range (gauge b ξ hm hq hξ)) =
      m * (m - 3) / 2 := by
  have hi : Function.Injective (gauge b ξ hm hq hξ) := fun _ _ h =>
    sym_injective hξ (congrArg (fun x => x.val.val) h)
  have H := LinearMap.finrank_range_add_finrank_ker (constraint b ξ)
  have D := Submodule.finrank_quotient_add_finrank (LinearMap.range (gauge b ξ hm hq hξ))
  rw [LinearMap.range_eq_top.mpr (onto b ξ hm hξ),finrank_top,finrank_tensors,
    Module.finrank_pi,Fintype.card_fin] at H
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi,Fintype.card_fin] at D
  rcases le_or_gt 3 m with hs | hs
  · have e : m * (m+1) = m * (m-3) + 4*m := by
      rw [Nat.mul_comm 4 m,← Nat.mul_add]
      congr 1
      omega
    omega
  · have hz : m = 1 := by
      have : m ≠ 2 := by rintro rfl; norm_num at hm
      have := NeZero.ne m
      omega
    simp only [hz] at H D ⊢
    omega

/-- A description of the quotient directly by its polarizations and gauge classes. -/
theorem physical_quotient (hm : (m : ℝ) ≠ 2) (hq : qb_g b ξ = 0) (hξ : ξ ≠ 0) :
    ∃ (S : Submodule ℝ (Mat m)) (K : Submodule ℝ S) (G : Submodule ℝ K),
      (∀ U, U ∈ S ↔ U.IsSymm) ∧
      (∀ U : S, U ∈ K ↔ Pop_g b ξ U.val = 0) ∧
      (∀ U : K, U ∈ G ↔ ∃ v, U.val.val = sym ξ v) ∧
      finrank ℝ (K ⧸ G) = m * (m-3) / 2 := by
  refine ⟨tensors m, LinearMap.ker (constraint b ξ),LinearMap.range (gauge b ξ hm hq hξ),
    ?_,kernel_iff b ξ hm hq hξ,?_,dimension b ξ hm hq hξ⟩
  · intro U
    constructor
    · intro h
      exact Matrix.ext fun i j => (show SymM U from h) j i
    · intro h
      exact fun i j => (h.apply i j).symm
  · intro U
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v,symI_eq_sym ξ v⟩
    · rintro ⟨v,h⟩
      exact ⟨v,Subtype.ext (Subtype.ext ((symI_eq_sym ξ v).trans h.symm))⟩

end PolarizationSpace

end VacuumTransport

end
