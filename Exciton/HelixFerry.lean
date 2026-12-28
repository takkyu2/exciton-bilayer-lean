module

public import Exciton.HelixUnit

/-! The true on-site pair has the same integer charge as its angular symbol. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Helix
open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate Kronecker
open Coupled

variable {T Z R ι : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
    [Fintype R] [Fintype ι] [DecidableEq ι] {U : ℝ}
variable (D : Layout T Z U) (z : ℂ)

open Layout

theorem bit_flow (x : Z) (b : Bool) {u v : Finset Z} (ht : bit x b u v ≠ 0) :
    Coupled.shift b = (u.card:ℤ)-v.card := by
  have he : decide (x ∈ u) = b ∧ v = flipAt x u := by
    by_contra hn
    rw [bit_apply,ite_eq_right hn] at ht
    exact ht rfl
  obtain ⟨rfl,rfl⟩ := he
  by_cases h : x ∈ u
  · have hh := card_pos.mpr (show u.Nonempty from ⟨x,h⟩)
    simp only [Coupled.shift,decide_eq_true h,ite_true,flipAt,ite_eq_left h,card_erase_of_mem h]
    omega
  simp [Coupled.shift,h,flipAt,card_insert_of_notMem]

theorem ferry_roll (x : Z) (b : Bool) :
    roll tally z (ferry x b) = Coupled.phase z (-Coupled.shift b) • ferry x b := by
  apply Helix.pure
  intro u v he
  exact bit_flow x b (u:=u.1) (v:=v.1) (left_ne_zero_of_mul he)

omit [Fintype T] [DecidableEq T] in
theorem signed_roll (a : T) (b : Bool) : roll tally z (D.singing a b) =
    Coupled.phase z (-Coupled.shift b) • D.singing a b := by
  simp only [singing,map_sum,map_smul,ferry_roll,smul_sum,smul_smul]
  simp only [mul_comm (color _ _)]

end Helix

end Exciton
