module

public import Exciton.MirrorResponse
public import Exciton.CellChecker
public import Exciton.Stiffness

/-! Exact complementary-filling symmetry for the physical even torus, including both twist directions. -/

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

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → ℕ} [∀ i, NeZero (S i)]

def light (S : ι → ℕ) [∀ i, NeZero (S i)] : Finset (Point S) :=
  univ.filter fun x => Tile.checker x = 1

theorem checker_color (x : Point S) : color (light S) x = (Tile.checker x : ℂ) := by
  have h := Tile.checker_sq x
  rcases (sq_eq_one_iff.mp (show Tile.checker x ^ 2 = 1 by rw [sq,h])) with h₁ | h₁ <;>
    norm_num [light,color,h₁]

theorem alternating (he : ∀ i, Even (S i)) (w : Edge S → ℝ) :
    Alternating (grid w) (light S) := by
  rintro ⟨x,i⟩
  rw [checker_color,checker_color]
  change (Tile.checker (tip (x,i)):ℂ) = -(Tile.checker x:ℂ)
  rw [Tile.checker_step he,Complex.ofReal_neg]

theorem symmetry (hs : ∀ i, 3 ≤ S i) (he : ∀ i, Even (S i)) (w : Edge S → ℝ)
    (h : m+n = Fintype.card (Point S)) (U β : ℝ) :
    (∀ A B, Z (grid w) m U β A B = Z (grid w) n U β A B) ∧
    (∀ x y, x ≠ y → (G (grid w) m U β 0 x y).re = (G (grid w) n U β 0 x y).re) ∧
    (∀ r s, stiffness w m U β r s = stiffness w n U β r s) := by
  have hp := Torus.proper hs w
  have ha := alternating he w
  refine ⟨partition h hp ha U β,fun _ _ hx => pair h hp ha U β hx,fun r s => ?_⟩
  rw [stiffness,stiffness,response h hp ha]

end Mirror

end Exciton
