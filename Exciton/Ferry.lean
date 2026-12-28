module

public import Exciton.CarryPath

/-! Physical pair creation and annihilation as shipped one-island operators. Their product is the measured exciton insertion. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y Z E : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E]
    {p : X → Z} {g : Net X E} {U : ℝ} {L : Finset X}

def ferry (z : Z) (b : Bool) := channel (bit z b) (bit z b)

def observe (x y : Z) := ferry x true * ferry y false

theorem ferry_star (z : Z) (b : Bool) : (ferry z b)ᴴ = ferry z (!b) := by
  rw [ferry,channel_adjoint,bit_adj]
  rfl

theorem observe_eq (x y : Z) : observe x y = exciton x * (exciton y)ᴴ := by
  rw [observe,ferry,ferry,channel_mul,mark_full]
  rfl

theorem ferry_norm (z : Z) (b : Bool) : ‖ferry z b‖ ≤ 1 := by
  apply contract
  rw [ferry,channel_adjoint,channel_mul,channel_mul,bit_partial]

theorem observe_norm (x y : Z) : ‖observe x y‖ ≤ 1 := by
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (ferry_norm _ _)).trans
    (ferry_norm _ _))

theorem observe_positive (x y : Z) : Kraus.Carrier (observe x y) := by
  rw [observe_eq,mark_full]
  exact Kraus.basic _

theorem ship_ferry (hp : Function.Injective p) (x : X) (b : Bool) :
    ship hp (ferry x b) = ferry (p x) b := by
  obtain ⟨M,h⟩ := place_exists (splitAtMap hp)
  apply faithful h.double (h.recovers (shipped hp _))
  rw [pad,ferry,← channel_one,← lace_channel]
  have hh : Through M (bit x b ⊗ₖ (1:Mat (Finset (Rest p)))) (bit (p x) b) := by
    have he := h.agree (.inl x) b
    cases b <;> simp only [orders,Bool.false_eq_true,ite_false,ite_true,
      fields,Sum.elim_inl,conjTranspose_kronecker,bit_adj,Bool.not_true,conjTranspose_one] at he <;>
      exact he
  exact channel_push hh hh

end Embed

end Exciton
