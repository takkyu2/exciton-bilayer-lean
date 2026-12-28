module

public import Exciton.Endcap

/-! Strict detectability in a single diagonal row, including balanced sublattices. -/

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

variable {L : Finset X}

theorem positive_row (hc : M.PosDef) {n : ℕ} (a : Fixed X n) (p : Bool)
    (ht : decide (x ∈ a.val) = p → (flipAt x a.val).card = m) :
    let W := (bit x p).submatrix (fun s : Fixed X n => s.val) (fun t : Fixed X m => t.val)
    let u := ((W ⊗ₖ W) *ᵥ flat M) (a,a)
    (decide (x ∈ a.val) = p → 0 < u) ∧ (decide (x ∈ a.val) ≠ p → u = 0) := by
  intro W u
  constructor
  · intro hp
    let b : Fixed X m := ⟨flipAt x a.val,ht hp⟩
    simp only [u,mulVec,dotProduct,Fintype.sum_prod_type,flat,kroneckerMap_apply,
      W,submatrix_apply,bit_apply,hp,true_and]
    rw [sum_eq_single b]
    · rw [sum_eq_single b]
      · simpa [b] using (show 0 < M b b from hc.diag_pos)
      · intro i _ hi
        have hi' : i.val ≠ flipAt x a.val := fun h => hi (Subtype.ext h)
        simp [hi']
      simp
    · intro i _ hi
      have hi' : i.val ≠ flipAt x a.val := fun h => hi (Subtype.ext h)
      simp [hi']
    simp
  intro hp
  simp [u,mulVec,dotProduct,kroneckerMap_apply,W,bit_apply,hp]

omit [Fintype X] in
theorem on_left (hx : x ∈ L) : color L x = 1 := ite_eq_left hx

theorem below_live (hr : m < L.card) (hc : M.PosDef) :
    up m L *ᵥ flat M ≠ 0 := by
  obtain ⟨s,hsl,hs⟩ := exists_subset_card_eq hr
  let a : Fixed X (m+1) := ⟨s,hs⟩
  let f (x : X) := color L x * (pair m x *ᵥ flat M) (a,a)
  have hp (x : X) : (x ∈ s → 0 < f x) ∧ (x ∉ s → f x = 0) := by
    have ht := positive_row (x := x) hc a true (fun h => by
      rw [flipAt,ite_eq_left (of_decide_eq_true h),card_erase_of_mem (of_decide_eq_true h),
        a.property,Nat.add_sub_cancel])
    constructor
    · intro hx
      unfold f
      rw [on_left (hsl hx),one_mul]
      exact ht.1 (decide_eq_true hx)
    exact fun hx => mul_eq_zero_of_right _ (ht.2 (by simpa [a] using hx))
  have hn : 0 < ∑ x ∈ s, f x :=
    sum_pos (fun x hx => (hp x).1 hx) (card_pos.mp (by omega))
  rw [sum_subset (subset_univ s) (fun x _ hx => (hp x).2 hx)] at hn
  intro hz
  apply hn.ne'
  simpa only [up,raise,sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,
    Pi.zero_apply] using congrFun hz (a,a)

theorem above_live (hl : Lᶜ.card ≤ m) (hm : m < Fintype.card X)
    {M : Mat (Fixed X (m+1))} (hc : M.PosDef) :
    (up m L)ᴴ *ᵥ flat M ≠ 0 := by
  have hh := card_add_card_compl L
  obtain ⟨s,hsl,hs⟩ := exists_subset_card_eq (show Fintype.card X - m ≤ L.card by omega)
  let a : Fixed X m := ⟨sᶜ,by rw [card_compl]; omega⟩
  let f (x : X) := color L x * ((pair m x)ᴴ *ᵥ flat M) (a,a)
  have hp (x : X) : (x ∈ s → 0 < f x) ∧ (x ∉ s → f x = 0) := by
    have ht := positive_row (x := x) hc a false (fun h => by
      have hx : x ∉ a.val := by simpa using h
      rw [flipAt,ite_eq_right hx,card_insert_of_notMem hx,a.property])
    unfold f pair inc
    rw [conjTranspose_kronecker,conjTranspose_submatrix,bit_adj,Bool.not_true]
    constructor
    · intro hx
      rw [on_left (hsl hx),one_mul]
      exact ht.1 (by simp [a,hx])
    exact fun hx => mul_eq_zero_of_right _ (ht.2 (by simpa [a] using hx))
  have hn : 0 < ∑ x ∈ s, f x :=
    sum_pos (fun x hx => (hp x).1 hx) (card_pos.mp (by omega))
  rw [sum_subset (subset_univ s) (fun x _ hx => (hp x).2 hx)] at hn
  intro hz
  apply hn.ne'
  simpa only [up,raise,conjTranspose_sum,conjTranspose_smul,Complex.star_def,color_bar,
    sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,
    Pi.zero_apply] using congrFun hz (a,a)

end Magnet

end Exciton
