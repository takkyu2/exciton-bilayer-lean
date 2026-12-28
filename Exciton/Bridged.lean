module

public import Exciton.PhaseTransfer

/-! Restriction of the fermionic hopping with its parity string and the phase of the second-order transfer. -/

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
  {m n : ℕ} {U : ℝ} {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
  {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}


def atTwo (m n : ℕ) (i : Duo X Y m n) := (i.1.val,i.2.val)

def bridge (C : Matrix X Y ℂ) : Mat (Finset X × Finset Y) :=
  ∑ x, ∑ y, C x y • ((bit x true ⊗ₖ 1) * (parity X ⊗ₖ bit y false))

theorem crossing (m n : ℕ) (C : Matrix X Y ℂ) :
    (bridge C).submatrix (atTwo (m+1) n) (atTwo m (n+1)) =
      ((-1:ℂ)^m) • transfer m n C := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [bridge,submatrix_apply,atTwo,Matrix.sum_apply,Matrix.smul_apply,
    ← mul_kronecker_mul,Matrix.one_mul,kroneckerMap_apply,parity,mul_diagonal,a.property,
    transfer,inc,conjTranspose_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change _ = _ * (C x y * (_ * (bit y true)ᴴ j.val b.val))
  rw [bit_adj,Bool.not_true]
  ring

def passage (g : Net X E) (f : Net Y R) (U : ℝ) (m n : ℕ)
    (C : Matrix X Y ℂ) (α β : ℝ) :=
  let T := (bridge C).submatrix (atTwo (m+1) n) (atTwo m (n+1))
  phased (pairPart g f (m+1) n U) (pairPart g f m (n+1) U)
    (pairProbe X Y (m+1) n) (pairProbe X Y m (n+1)) U (weight 1 α • T) (weight 1 β • T)

theorem amplitude (hg : Proper g) (hf : Proper f) (hu : 0 < U)
    (hm : UnitState g U M) (hq : UnitState f U Q)
    (hn : UnitState g U N) (hp : UnitState f U P) (C : Matrix X Y ℂ) (α β : ℝ) :
    star (flat (N ⊗ₖ P)) ⬝ᵥ passage g f U m n C α β *ᵥ flat (M ⊗ₖ Q) =
      -(weight 1 (α-β) * exchange g f U M Q N P C) := by
  simp only [passage,crossing,smul_smul]
  rw [(pair_recognizes X Y m n).angle (pair_rest hg hf hn hp) (pair_rest hg hf hm hq) hu]
  have hs : (weight 1 α * (-1:ℂ)^m) * conj (weight 1 β * (-1:ℂ)^m) =
      weight 1 (α-β) := by
    rw [map_mul,map_pow,map_neg,map_one,weight_conj,mul_mul_mul_comm,← mul_pow]
    simp [weight,sub_eq_add_neg,add_mul,Complex.exp_add]
  rw [hs]
  rfl

theorem strictly_negative (hg : Proper g) (hf : Proper f) (hu : 0 < U)
    (hm : UnitState g U M) (hq : UnitState f U Q)
    (hn : UnitState g U N) (hp : UnitState f U P) {C : Matrix X Y ℂ} (hc : C ≠ 0) :
    star (flat (N ⊗ₖ P)) ⬝ᵥ passage g f U m n C 0 0 *ᵥ flat (M ⊗ₖ Q) < 0 := by
  rw [amplitude hg hf hu hm hq hn hp,sub_self,show weight 1 0 = 1 by simp [weight],one_mul]
  exact neg_neg_of_pos (exchange_pos hg hf hu hm hq hn hp hc)


end Virtual

end Exciton
