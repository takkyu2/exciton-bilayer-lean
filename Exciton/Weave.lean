module

public import Exciton.Rise

/-! The staggered change of layer intertwines the original Hubbard Hamiltonians, including the repulsion. -/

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

def relay (m : ℕ) (x y : X) := O m x y ⊗ₖ 1 + (1 : Mat (Fixed X m)) ⊗ₖ O m x y
def toll (m : ℕ) (x : X) := O m x x ⊗ₖ ((1 : Mat (Fixed X m)) - O m x x)

theorem relay_step (m : ℕ) (x y z : X) :
    relay (m+1) x y * pair m z - pair m z * relay m x y =
      if y = z then inc m x ⊗ₖ inc m z + inc m z ⊗ₖ inc m x else 0 := by
  simp only [relay,pair,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]
  rw [sub_eq_iff_eq_add.mp (inc_bracket m x y z)]
  split <;> simp only [zero_add,add_kronecker,kronecker_add] <;> abel

theorem relay_comm (m : ℕ) (σ : X → ℂ) (x y : X) :
    relay (m+1) x y * raise m σ - raise m σ * relay m x y =
      σ y • (inc m x ⊗ₖ inc m y + inc m y ⊗ₖ inc m x) := by
  simp only [raise,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← sum_sub_distrib,← smul_sub,relay_step]
  rw [sum_eq_single y]
  · simp
  · intro z _ hn; simp [Ne.symm hn]
  simp

theorem relay_through (m : ℕ) (he : σ x = -σ y) :
    Through (raise m σ) (relay (m+1) x y + relay (m+1) y x)
      (relay m x y + relay m y x) := by
  rw [Through,Matrix.add_mul,Matrix.mul_add,← sub_eq_zero,add_sub_add_comm,relay_comm,
    relay_comm,he,neg_smul,add_comm (inc m y ⊗ₖ inc m x),add_neg_cancel]

theorem toll_step (m : ℕ) (x z : X) : Through (pair m z) (toll (m+1) x) (toll m x) := by
  simp only [Through,toll,pair,← mul_kronecker_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one]
  by_cases he : x = z
  · subst z
    simp [inc_left,inc_right]
  have ht : O (m+1) x x * inc m z = inc m z * O m x x :=
    sub_eq_zero.mp (by rw [inc_bracket,ite_eq_right he])
  rw [ht]

theorem toll_through (m : ℕ) (σ : X → ℂ) (x : X) :
    Through (raise m σ) (toll (m+1) x) (toll m x) := by
  simp only [Through,raise,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  exact sum_congr rfl fun z _ => congrArg (σ z • ·) (toll_step m x z)

theorem h0 (hg : Proper g) (m : ℕ) (U : ℝ) :
    H g m U 0 0 =
      -(∑ i, (g.amp i : ℂ) • (relay m (g.dst i) (g.src i) +
         relay m (g.src i) (g.dst i))) + U • ∑ x : X, toll m x := by
  have ht : ∑ x : X, toll m x = (m:ℂ) • (1:Mat (Sector X m)) -
      ∑ x : X, O m x x ⊗ₖ O m x x := by
    simp only [toll,kron_sub_right,sum_sub_distrib,← kron_sum_left,number_sum,
      smul_kronecker,one_kronecker_one]
  rw [H_pair hg,ht,neg_zero]
  congr 1
  rw [sub_eq_add_neg,← neg_add]
  simp only [kinetic,Exciton.walk,weight,Pi.zero_apply,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,mul_one,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,O_adj,add_kronecker,kronecker_add,kron_sum_left,kron_sum_right,
    smul_kronecker,kronecker_smul,relay,smul_add,sum_add_distrib]
  abel

theorem raise_intertwines (hg : Proper g) (hs : ∀ i, σ (g.dst i) = -σ (g.src i))
    (m : ℕ) (U : ℝ) :
    Through (raise m σ) (H g (m+1) U 0 0) (H g m U 0 0) := by
  rw [h0 hg,h0 hg]
  exact ((Through.sum _ fun i _ => (relay_through m (hs i)).smul _).neg).add
    ((Through.sum _ fun x _ => toll_through _ _ x).real _)

end Magnet

end Exciton
