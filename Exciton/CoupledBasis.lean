module

public import Exciton.CoupledSquare

/-! Identifying the successive spin levels with the actual canonical numbers on an island. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {U : ℝ}
    {g : Net X E} {L : Finset X} {C : Mat X}

def numbers (hn : n + Lᶜ.card = L.card) : At n ≃ Magnet.Band L where
  toFun i := ⟨i.val+Lᶜ.card,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  invFun u := ⟨u.val-Lᶜ.card,by have := band_hi u; omega⟩
  left_inv i := by ext; simp
  right_inv u := by ext; simp [Nat.sub_add_cancel (band_lo u)]

def labels (hn : n + Lᶜ.card = L.card) := Equiv.prodCongr (numbers hn) (numbers hn)

theorem number_eq (hn : n + Lᶜ.card = L.card) (i : At n) :
    (numbers hn i).val = i.val+Lᶜ.card := rfl

theorem number_value (hn : n + Lᶜ.card = L.card) (i : At n) :
    (2:ℂ)*(numbers hn i).val - Fintype.card X = 2*(coord i:ℂ) := by
  rw [number_eq,← card_add_card_compl L,← hn]
  unfold coord
  push_cast
  ring

theorem number_rung (hn : n + Lᶜ.card = L.card) (i : At n) :
    rung L (numbers hn i).val = pace i := by
  rw [rung,number_eq,← hn,pace]
  push_cast
  congr 1
  ring

theorem number_step (hn : n + Lᶜ.card = L.card) (i j : At n) :
    (numbers hn i).val = (numbers hn j).val+1 ↔ i.val = j.val+1 := by
  rw [number_eq,number_eq]
  omega

theorem number_same (hn : n + Lᶜ.card = L.card) (i j : At n) :
    (numbers hn i).val = (numbers hn j).val ↔ i=j := by
  simp only [number_eq,Nat.add_right_cancel_iff,Fin.val_inj]

end Coupled

end Exciton
