module

public import Exciton.Rise

/-! A pair creation or annihilation acts without signs on diagonal trial vectors. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

def trial (m : ℕ) (f : Finset X → ℂ) : Sector X m → ℂ :=
  fun i => if i.1 = i.2 then f i.1.val else 0

theorem bit_trial {n m : ℕ} (x : X) (p : Bool) (f : Finset X → ℂ)
    (h : ∀ s : Fixed X n, decide (x ∈ s.val) = p → (flipAt x s.val).card = m) :
    let W := (bit x p).submatrix (fun s : Fixed X n => s.val) (fun t : Fixed X m => t.val)
    (W ⊗ₖ W) *ᵥ trial m f =
      trial n (fun s => if decide (x ∈ s) = p then f (flipAt x s) else 0) := by
  intro W
  funext ⟨i,j⟩
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,trial,kroneckerMap_apply,
    mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,W,submatrix_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    by_cases hi : decide (x ∈ i.val) = p
    · let b : Fixed X m := ⟨flipAt x i.val,h i hi⟩
      rw [sum_eq_single b]
      · simp [b,bit_apply,hi]
      · intro t _ hn
        have ht : t.val ≠ flipAt x i.val := fun he => hn (Subtype.ext he)
        simp [bit_apply,ht]
      simp
    simp [bit_apply,hi]
  rw [ite_eq_right hij]
  refine sum_eq_zero fun t _ => ?_
  by_cases ht : t.val = flipAt x i.val
  · have ht' : t.val ≠ flipAt x j.val := fun h' =>
      hij (Subtype.ext (by simpa using congrArg (flipAt x) (ht.symm.trans h')))
    simp [bit_apply,ht']
  simp [bit_apply,ht]

theorem pair_trial (m : ℕ) (x : X) (f : Finset X → ℂ) :
    pair m x *ᵥ trial m f =
      trial (m+1) (fun s => if x ∈ s then f (s.erase x) else 0) := by
  have ht := bit_trial (n := m+1) (m := m) x true f (fun s hs => by
    have hx := of_decide_eq_true hs
    rw [flipAt,ite_eq_left hx,card_erase_of_mem hx,s.property,Nat.add_sub_cancel])
  refine ht.trans ?_
  funext s
  by_cases hx : x ∈ s.1.val <;> simp [trial,flipAt,hx]

theorem pair_back (m : ℕ) (x : X) (f : Finset X → ℂ) :
    (pair m x)ᴴ *ᵥ trial (m+1) f =
      trial m (fun s => if x ∈ s then 0 else f (insert x s)) := by
  have ht := bit_trial (n := m) (m := m+1) x false f (fun s hs => by
    have hx : x ∉ s.val := by simpa using hs
    rw [flipAt,ite_eq_right hx,card_insert_of_notMem hx,s.property])
  rw [pair,inc,conjTranspose_kronecker,conjTranspose_submatrix,bit_adj,Bool.not_true]
  refine ht.trans ?_
  funext s
  by_cases hx : x ∈ s.1.val <;> simp [trial,flipAt,hx]

theorem raise_trial (m : ℕ) (σ : X → ℂ) (f : Finset X → ℂ) :
    raise m σ *ᵥ trial m f =
      trial (m+1) (fun s => ∑ x ∈ s, σ x * f (s.erase x)) := by
  simp only [raise,sum_mulVec,smul_mulVec,pair_trial]
  funext ⟨i,j⟩
  by_cases hij : i = j
  · subst j
    simp [trial]
  simp [trial,hij]

theorem lower_trial (m : ℕ) (σ : X → ℂ) (f : Finset X → ℂ) :
    (raise m σ)ᴴ *ᵥ trial (m+1) f =
      trial m (fun s => ∑ x ∈ sᶜ, conj (σ x) * f (insert x s)) := by
  simp only [raise,conjTranspose_sum,conjTranspose_smul,sum_mulVec,smul_mulVec,pair_back,
    Complex.star_def]
  funext ⟨i,j⟩
  by_cases hij : i = j
  · subst j
    simp only [trial,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ite_true,mul_ite,
      mul_zero]
    rw [show (i.valᶜ) = univ.filter (fun x => x ∉ i.val) by ext; simp,sum_filter]
    simp only [ite_not]
  simp [trial,hij]

end Magnet

end Exciton
