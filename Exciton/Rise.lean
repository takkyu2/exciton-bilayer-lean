module

public import Exciton.First
public import Exciton.Through

/-! Rectangular maps between exact adjacent particle sectors. The parity phase cancels in a pair product. -/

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

def inc (m : ℕ) (x : X) : Matrix (Fixed X (m+1)) (Fixed X m) ℂ :=
  (bit x true).submatrix Subtype.val Subtype.val

def pair (m : ℕ) (x : X) : Matrix (Sector X (m+1)) (Sector X m) ℂ :=
  inc m x ⊗ₖ inc m x

def raise (m : ℕ) (σ : X → ℂ) := ∑ x, σ x • pair m x

theorem inc_support (h : bit x true s t ≠ 0) :
    x ∈ s ∧ t = s.erase x ∧ s.card = t.card + 1 := by
  rw [bit_apply] at h
  split_ifs at h with he
  · have hx := of_decide_eq_true he.1
    have ht : t = s.erase x := by rw [he.2,flipAt,ite_eq_left hx]
    exact ⟨hx,ht,by rw [ht,card_erase_add_one hx]⟩
  exact (h rfl).elim

theorem inc_bracket (m : ℕ) (x y z : X) :
    O (m+1) x y * inc m z - inc m z * O m x y =
      if y = z then inc m x else 0 := by
  ext s r
  have h₁ : (O (m+1) x y * inc m z) s r =
      (singleHop x y * bit z true) s.val r.val := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine sum_bij_ne_zero (fun i _ _ => i.val) (fun _ _ _ => mem_univ _)
      (fun _ _ _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ _ => rfl)
    intro i _ h
    have hz := (singleHop_preserves (left_ne_zero_of_mul h)).symm.trans s.property
    exact ⟨⟨i,hz⟩,mem_univ _,h,rfl⟩
  have h₂ : (inc m z * O m x y) s r =
      (bit z true * singleHop x y) s.val r.val := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine sum_bij_ne_zero (fun i _ _ => i.val) (fun _ _ _ => mem_univ _)
      (fun _ _ _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ _ => rfl)
    intro i _ h
    have hz := (singleHop_preserves (right_ne_zero_of_mul h)).trans r.property
    exact ⟨⟨i,hz⟩,mem_univ _,h,rfl⟩
  rw [Matrix.sub_apply,h₁,h₂,← Matrix.sub_apply]
  change (bracket (singleHop x y) (bit z true)) _ _ = _
  rw [bracket_single]
  by_cases h : y = z <;> simp [h,inc]

theorem inc_right (m : ℕ) (x : X) : inc m x * O m x x = 0 := by
  ext s t
  rw [O_diag,mul_diagonal,Matrix.zero_apply]
  split
  · next hx =>
    rw [mul_one]
    by_contra hn
    have ht := (inc_support (s := s.val) (t := t.val) (x := x) hn).2.1
    rw [ht] at hx
    exact notMem_erase _ _ hx
  rw [mul_zero]

theorem inc_left (m : ℕ) (x : X) : O (m+1) x x * inc m x = inc m x := by
  simpa only [inc_right,sub_zero,ite_true] using inc_bracket m x x x

theorem inc_pair (m : ℕ) (x y : X) : inc m x * (inc m y)ᴴ = O (m+1) x y := by
  ext s r
  rw [inc,inc,conjTranspose_submatrix,bit_adj,O,submatrix_apply,singleHop,Matrix.mul_apply,Matrix.mul_apply]
  refine sum_bij_ne_zero (fun i _ _ => i.val) (fun _ _ _ => mem_univ _)
    (fun _ _ _ _ _ _ h => Subtype.ext h) ?_ ?_
  · intro i _ h
    have ht := (inc_support (left_ne_zero_of_mul h)).2.2
    rw [s.property] at ht
    exact ⟨⟨i,Nat.succ.inj ht.symm⟩,mem_univ _,h,rfl⟩
  intro i _ _; rfl

theorem pair_product (m : ℕ) (x y : X) :
    pair m x * (pair m y)ᴴ = block (m+1) (exciton x * (exciton y)ᴴ) := by
  rw [pair,pair,conjTranspose_kronecker,← mul_kronecker_mul,inc_pair,block_exciton]

end Magnet

end Exciton
