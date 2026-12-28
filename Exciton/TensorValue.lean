module

public import Exciton.TensorRise
public import Exciton.PureAverage

/-! The scalar spin correlation is independent of the canonical weight on the ground multiplet. -/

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

def cross (g : Net X E) (m : ℕ) (U : ℝ) (x y : X) :=
  groundG g m U x y + groundG g m U y x

def dotSpin (g : Net X E) (m : ℕ) (U : ℝ) (x y : X) :=
  groundAverage (H_hermitian g m U 0 0) (scalarSpin m x y)

theorem cross_value (h : Connected g U) (hm : m ≤ Fintype.card X)
    (hu : UnitState g U M) (x y : X) : readAt M (transverse m x y) = cross g m U x y := by
  rw [cross,transverse,read_add,pure_g h hm hu,pure_g h hm hu]

theorem dot_value (h : Connected g U) (hm : m ≤ Fintype.card X)
    (hu : UnitState g U M) (x y : X) :
    dotSpin g m U x y = readAt M (vertical m x y) + 2*cross g m U x y := by
  rw [dotSpin,pure_average h hm hu,scalarSpin,read_add,read_add,
    cross_value h hm hu,add_assoc,two_mul]

theorem dot_adjacent (h : Connected g U) (hs : Alternating g L)
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (hl : Lᶜ.card ≤ m) (hr : m < L.card) :
    dotSpin g m U x y = dotSpin g (m+1) U x y := by
  have ha := hr.le.trans (card_le_univ _)
  have hb : m+1 ≤ Fintype.card X := hr.trans_le (card_le_univ _)
  have hu := h.unit ha
  have hv := h.unit hb
  have hh := congrArg (fun A => star (flat (h.vec hb)) ⬝ᵥ A *ᵥ flat (h.vec ha))
    (show scalarSpin _ x y * up m L = _ from spin_through m hx hy hne)
  simp only [← mulVec_mulVec] at hh
  rw [rung_up h hs hl hr hu hv,← inner_shift (R := up m L),rung_down h hs hl hr hu hv,
    star_smul,smul_dotProduct,Complex.star_def,Complex.conj_ofReal,mulVec_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
  rw [dotSpin,dotSpin,pure_average h ha hu,pure_average h hb hv]
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (rung_pos hl hr).ne') hh.symm

theorem dot_top (h : Connected g U) (hs : Alternating g L)
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) :
    dotSpin g m U x y = dotSpin g L.card U x y := by
  induction hr using Nat.decreasingInduction with
  | self => rfl
  | of_succ m hm ih =>
    exact (dot_adjacent h hs hx hy hne hl hm).trans (ih (by omega))

end Magnet

end Exciton
