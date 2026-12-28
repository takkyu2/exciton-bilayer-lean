module

public import Exciton.SpinKron

/-! Reorder the species and the components, including both interaction sums. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

def shuffle (X Y : Type) : Both X Y ≃ (Fock X × Fock Y) :=
  Equiv.prodProdProdComm (Finset X) (Finset Y) (Finset X) (Finset Y)

def lace (A : Mat (Fock X)) (B : Mat (Fock Y)) :=
  (A ⊗ₖ B).submatrix (shuffle X Y) (shuffle X Y)

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem lace_channel (A B : Mat (Finset X)) (D F : Mat (Finset Y)) :
    channel (A ⊗ₖ D) (B ⊗ₖ F) = lace (channel A B) (channel D F) := by
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [channel,lace,submatrix_apply,shuffle,Equiv.prodProdProdComm_apply,kroneckerMap_apply,
    Matrix.map_apply,map_mul]
  ring

omit [Fintype X] [Fintype Y] in
theorem lace_left (A : Mat (Finset X)) :
    liftField (A ⊗ₖ (1:Mat (Finset Y))) = lace (liftField A) 1 := by
  have ht : (1:Mat (Finset X × Finset Y)) =
      (1:Mat (Finset X)) ⊗ₖ (1:Mat (Finset Y)) := one_kronecker_one.symm
  rw [liftField,ht,lace_channel,lace_channel,channel_one,liftField]
  unfold lace
  rw [add_kronecker]
  rfl

omit [Fintype X] [Fintype Y] in
theorem lace_right (B : Mat (Finset Y)) :
    liftField ((1:Mat (Finset X)) ⊗ₖ B) = lace 1 (liftField B) := by
  have ht : (1:Mat (Finset X × Finset Y)) =
      (1:Mat (Finset X)) ⊗ₖ (1:Mat (Finset Y)) := one_kronecker_one.symm
  rw [liftField,ht,lace_channel,lace_channel,channel_one,liftField]
  unfold lace
  rw [kronecker_add]
  rfl

theorem shifted_eq (hg : Proper g) (U : ℝ) :
    Magnet.shifted (atHalf_hermitian g U) = liftField (largePart g U) -
    U • ∑ x : X, channel (singleHop x x) (singleHop x x) := by
  have he := atHalf_generator hg U
  change -atHalf g U = liftField (Magnet.drive g U) +
    U • ∑ x : X, channel (singleHop x x) (singleHop x x) at he
  rw [Magnet.shifted]
  conv => lhs; lhs; rw [neg_eq_iff_eq_neg.mp he]
  rw [largePart,lift_sub,lift_real,
    show liftField (1:Mat (Finset X)) = 1 + 1 by rw [liftField,channel_one],
    show -Magnet.drive g U = (-1:ℝ) • Magnet.drive g U by simp,lift_real]
  module

theorem union_eq (hg : Proper g) (hf : Proper f) (U : ℝ) :
    unionH g f U = (tandem (Magnet.shifted (atHalf_hermitian g U))
      (Magnet.shifted (atHalf_hermitian f U))).submatrix (shuffle X Y) (shuffle X Y) := by
  change liftField (combined g f U) - U • ∑ i, channel (allProbes X Y i) (allProbes X Y i) = _
  simp only [shifted_eq hg,shifted_eq hf,combined,tandem,lift_add,lace_left,lace_right,
    allProbes,together,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    supportProbe,lace_channel,channel_one]
  ext i j
  simp only [lace,submatrix_apply,kroneckerMap_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum,sub_mul,mul_sub,
    smul_mul_assoc,mul_smul_comm,smul_add]
  abel


end Virtual

end Exciton
