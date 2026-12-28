module

public import Exciton.Port

/-! The local commutator with the lowering map recovers the difference of physical layer populations. -/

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
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

variable {N : Mat (Fixed X (m+1))} {P' : Mat (Fixed X (m+2))}

def polar (m : ℕ) (x : X) := relay m x x - 1

def source (m : ℕ) (L : Finset X) (x : X) :=
  ∑ y, color L y • (O m x y ⊗ₖ O m x y)

theorem source_step (m : ℕ) (L : Finset X) (x : X) :
    source (m+1) L x = pair m x * (up m L)ᴴ := by
  simp only [source,up,raise,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    color_bar,Matrix.mul_sum,Matrix.mul_smul,pair_product,block_exciton]

theorem source_empty (L : Finset X) (x : X) : source 0 L x = 0 := by
  have ho (y : X) : O 0 x y = 0 := by
    ext s t
    have hs : s.val = ∅ := card_eq_zero.mp s.property
    simp [O,hs,singleHop_apply]
  simp [source,ho]

theorem inc_inverse (m : ℕ) (x y : X) :
    (inc m y)ᴴ * inc m x = (if y = x then 1 else 0) - O m x y := by
  have ht : (inc m y)ᴴ * inc m x =
      (bit y false * bit x true).submatrix Subtype.val Subtype.val := by
    ext i j
    rw [inc,inc,conjTranspose_submatrix,bit_adj,submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
    refine sum_bij_ne_zero (fun i _ _ => i.val) (fun _ _ _ => mem_univ _)
      (fun _ _ _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ _ => rfl)
    intro k _ h
    have h₁ := (inc_support (right_ne_zero_of_mul h)).2.2
    rw [j.property] at h₁
    exact ⟨⟨k,h₁⟩,mem_univ _,h,rfl⟩
  have hk := bit_anti y x false true
  simp at hk
  rw [ht,eq_sub_iff_add_eq.mpr hk,submatrix_sub]
  by_cases hy : y = x
  · simp [hy,O,singleHop]
  simp [hy,O,singleHop]

theorem source_local (m : ℕ) (x y : X) :
    (O m x y ⊗ₖ O m x y) - (pair m y)ᴴ * pair m x = if y = x then polar m x else 0 := by
  rw [pair,pair,conjTranspose_kronecker,← mul_kronecker_mul,inc_inverse]
  by_cases hy : y = x
  · subst y
    have hk (A B C : Mat (Fixed X m)) : (A-B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
      ext; exact sub_mul _ _ _
    rw [ite_eq_left rfl,ite_eq_left rfl,hk,kron_sub_right,kron_sub_right,one_kronecker_one,
      polar,relay]
    abel
  rw [ite_eq_right hy,ite_eq_right hy,zero_sub,neg_kronecker,kronecker_neg,neg_neg,sub_self]

theorem source_comm (m : ℕ) (L : Finset X) (x : X) :
    source m L x - (up m L)ᴴ * pair m x = color L x • polar m x := by
  simp only [source,up,raise,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    color_bar,Matrix.sum_mul,Matrix.smul_mul,← sum_sub_distrib,← smul_sub,source_local]
  rw [sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  simp

omit [Fintype X] in
theorem color_sq (L : Finset X) (x : X) : color L x * color L x = 1 := by
  unfold color; split <;> simp

theorem source_polar (m : ℕ) (L : Finset X) (x : X) :
    polar m x = color L x • (source m L x - (up m L)ᴴ * pair m x) := by
  rw [source_comm,smul_smul,color_sq,one_smul]

end Magnet

end Exciton
