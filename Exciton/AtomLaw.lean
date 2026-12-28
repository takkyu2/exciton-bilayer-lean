module

public import Exciton.AtomPrice

/-! Exact spin-half exchange on a singleton pair, with zero shift on both polarized states. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atom
set_option synthInstance.maxSize 512

open Torus Magnet Cold Embed Spread Weak Virtual
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {E R : Type} [Fintype E] [Fintype R] {g : Net Unit E} {f : Net Unit R} {U : ℝ}
  {n m : ℕ}

abbrev sites := (univ : Finset Unit)
theorem live : sitesᶜ.card < sites.card := by decide

abbrev Bit := Magnet.Band sites
def asBit (b : Bool) : Bit := ⟨b.toNat,by cases b <;> decide⟩

def bitMap : Bool ≃ Bit where
  toFun := asBit
  invFun i := decide (i.val = 1)
  left_inv b := by cases b <;> decide
  right_inv i := by
    have hi : i.val ≤ 1 := (mem_Icc.mp i.property).2
    apply Subtype.ext
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with he|he <;> simp [asBit,he]

theorem one_bond (h : Connected g U) (k : Connected f U) :
    Virtual.bond h k live live 1 = 2/(U:ℂ) := by
  have hh : rung sites sitesᶜ.card = 1 := by simp [rung,sites]
  rw [Virtual.bond,hh]
  simp only [one_state h,one_state k,Complex.ofReal_one,mul_one,div_one]
  exact value h k

theorem empty_shift (h : Connected g U) (k : Connected f U) :
    Virtual.offset h k live live 1 1 = -(2/(U:ℂ))/2 := by
  rw [Virtual.offset,one_bond]
  have he : Virtual.price g f U 1 (h.vec (card_le_univ sitesᶜ)) (k.vec (card_le_univ sitesᶜ)) = 0 :=
    price_zero g f U _ _ _
  rw [he]
  simp [longitudinal,sites]
  ring

def ideal (a b c d : Bool) : ℂ :=
  if a=b then 0 else (if a=c ∧ b=d then 1 else 0) + (if a=d ∧ b=c then 1 else 0)

theorem local_law (h : Connected g U) (k : Connected f U) (a b c d : Bool) :
    Virtual.law h k sites sites 1 1 (asBit a,asBit b) (asBit c,asBit d) =
      -(2/(U:ℂ)) * ideal a b c d := by
  rw [Virtual.law,dite_eq_left ⟨live,live⟩,Matrix.of_apply,one_bond,empty_shift]
  have hz : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [asBit,spinEntry,mainEntry,outEntry,longitudinal,rung,sites,ideal,hz] <;> ring

end Atom

end Exciton
