module

public import Exciton.Polar

/-! All local layer imbalances are linear along the multiplet with a fixed sublattice sign. -/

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

def polarization (M : Mat (Fixed X m)) (x : X) := star (flat M) ⬝ᵥ polar m x *ᵥ flat M

variable (h : Connected g U) (hs : Alternating g L) (hsz : Lᶜ.card < L.card)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) (hu : UnitState g U M) (x : X)
include h hs hsz hl hr hu

theorem source_value :
    star (flat M) ⬝ᵥ source m L x *ᵥ flat M =
      port h hsz x * (((m:ℂ)-Lᶜ.card)*((L.card:ℂ)+1-m)) := by
  cases m with
  | zero =>
    have hb : Lᶜ.card = 0 := by omega
    simp [hb,source_empty]
  | succ m =>
    rw [source_step,← mulVec_mulVec]
    by_cases ha : Lᶜ.card ≤ m
    · have hn : m ≤ Fintype.card X := (Nat.le_succ m).trans (hr.trans (card_le_univ _))
      rw [rung_down h hs ha hr (h.unit hn) hu,mulVec_smul,dotProduct_smul,smul_eq_mul]
      rw [show star (flat M) ⬝ᵥ pair m x *ᵥ flat (h.vec hn) = _ from
        pair_entry h hs ha hr (h.unit hn) hu x]
      push_cast
      linear_combination port h hsz x * rung_sq ha hr
    have hb : Lᶜ.card = m+1 := by omega
    rw [bottom_weight h hs (by omega) hr hu.first,mulVec_zero,dotProduct_zero,hb]
    push_cast; ring

theorem return_value :
    star (flat M) ⬝ᵥ ((up m L)ᴴ * pair m x) *ᵥ flat M =
      port h hsz x * (((m:ℂ)+1-Lᶜ.card)*((L.card:ℂ)-m)) := by
  rw [← mulVec_mulVec,← inner_swap]
  rcases lt_or_eq_of_le hr with ha|ha
  · have hn : m+1 ≤ Fintype.card X := ha.trans_le (card_le_univ _)
    rw [rung_up h hs hl ha hu (h.unit hn),star_smul,smul_dotProduct,Complex.star_def,
      Complex.conj_ofReal,smul_eq_mul]
    rw [show star (flat (h.vec hn)) ⬝ᵥ pair m x *ᵥ flat M = _ from
      pair_entry h hs hl ha hu (h.unit hn) x]
    linear_combination port h hsz x * rung_sq hl ha
  rw [top_weight h hs hl ha.ge (hr.trans (card_le_univ _)) hu.first,star_zero,
    zero_dotProduct,show (L.card:ℂ) - ↑m = 0 by rw [ha,sub_self]]
  ring

theorem spin_profile :
    polarization M x = color L x * port h hsz x * (2*(m:ℂ)-Fintype.card X) := by
  rw [polarization,source_polar m L x,smul_mulVec,dotProduct_smul,smul_eq_mul,
    sub_mulVec,dotProduct_sub,source_value h hs hsz hl hr hu,
    return_value h hs hsz hl hr hu,← card_add_card_compl L,Nat.cast_add]
  ring


end Magnet

end Exciton
