module

public import Exciton.TensorSlope
public import Exciton.TensorQuadratic

/-! Exact rotation of a two-site transverse correlator to its top-weight longitudinal correlator. -/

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

theorem slope_law (h : Connected g U) (hs : Alternating g L)
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (hl : Lᶜ.card ≤ m) (hr : m < L.card) :
    slope g U L (m+1) x y - slope g U L m x y =
    6 * cross g (m+1) U x y - 2 * dotSpin g L.card U x y := by
  have ha : Lᶜ.card ≤ m+1 := by omega
  have hb : m+1 ≤ Fintype.card X := hr.trans_le (card_le_univ _)
  have hv := h.unit hb
  have he := congrArg (readAt (h.vec hb)) (mixed_return m hx hy)
  rw [read_sub,mix_next h hs hx hy ha hr hv,mix_back h hs hx hy hl hr hv,read_sub,
    read_add,read_add,cross_value h hb hv] at he
  rw [he,← dot_top h hs hx hy hne ha hr,dot_value h hb hv]
  ring

def share (L : Finset X) (m : ℕ) : ℝ :=
  ((L.card:ℝ)-m)*(m-(Lᶜ.card:ℝ)) / (((L.card:ℝ)-Lᶜ.card)*(L.card-Lᶜ.card-1:ℝ))

theorem tensor_profile (h : Connected g U) (hs : Alternating g L)
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (hsz : Lᶜ.card+1 < L.card)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) {R : Mat (Fixed X L.card)}
    (hu : UnitState g U R) :
    cross g m U x y = (1-2*(share L m:ℂ)) * cross g L.card U x y +
      2*(share L m:ℂ)*readAt R (vertical L.card x y) := by
  have he := quadratic_law (F := fun j => cross g j U x y)
    (Z := dotSpin g L.card U x y) hsz
    (fun j hj hj' => slope_law h hs hx hy hne hj hj') hl hr
  rw [dot_value h (card_le_univ L) hu] at he
  rw [he,share]
  push_cast
  ring

end Magnet

end Exciton
