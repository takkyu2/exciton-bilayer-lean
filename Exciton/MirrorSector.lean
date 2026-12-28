module

public import Exciton.MirrorStrings

/-! The fixed-number transformation interchanges the endpoints of each hopping operator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Mirror
open Magnet
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m n : ℕ} {x y : X} {L : Finset X}

def invert (h : m+n = Fintype.card X) (L : Finset X) : Signs (Fixed X n) (Fixed X m) where
  e := {
    toFun s := ⟨s.valᶜ,by rw [card_compl,s.property]; omega⟩
    invFun s := ⟨s.valᶜ,by rw [card_compl,s.property]; omega⟩
    left_inv s := Subtype.ext (compl_compl _)
    right_inv s := Subtype.ext (compl_compl _) }
  s i := label L i.val
  sq i := label_sq L i.val

variable (h : m+n = Fintype.card X)

theorem restrict_single (L : Finset X) (x y : X) :
    (invert h L).change (O m x y) =
      ((reflect L).change (singleHop x y)).submatrix
        (fun s : Fixed X n => s.val) Subtype.val := by rfl

theorem hopping (L : Finset X) (hx : x ≠ y) :
    (invert h L).change (O m x y) = (-(color L x * color L y)) • O n y x := by
  have hh := eq_neg_of_add_eq_zero_left (bit_cross hx false true)
  rw [restrict_single,singleHop,map_mul,reflect_bit,reflect_bit,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,show (!true) = false by rfl,show (!false) = true by rfl,hh,
    smul_neg,neg_smul]
  rfl

theorem number (L : Finset X) (x : X) :
    (invert h L).change (O m x x) = 1 - O n x x := by
  have hh : bit x false * bit x true = 1 - singleHop x x :=
    eq_sub_of_add_eq (bit_unit x false)
  rw [restrict_single,singleHop,map_mul,reflect_bit,reflect_bit,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,paint_sq,one_smul,show (!true) = false by rfl,
    show (!false) = true by rfl,hh,submatrix_sub,Pi.sub_apply,Pi.sub_apply,sub_one]
  rfl

theorem observe (L : Finset X) (hx : x ≠ y) :
    (invert h L).duplicate.change (block m (exciton x * (exciton y)ᴴ)) =
    block n (exciton y * (exciton x)ᴴ) := by
  rw [block_exciton,block_exciton,Signs.kron,hopping h L hx,smul_kronecker,kronecker_smul,
    smul_smul,neg_mul_neg,mul_mul_mul_comm (color L x) (color L y),paint_sq,paint_sq,
    one_mul,one_smul]

end Mirror

end Exciton
