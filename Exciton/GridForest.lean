module

public import Exciton.GridPlots

/-! Realizing the two mirror trees, oriented dimers and isolated sites as microscopic islands. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 512

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

def treeAt (h : Wide s r) (b : Bool) (x : Wood d s r) : Full d s r :=
  (b,⟨position x,position_fits h x⟩)

omit [NeZero r] in
theorem at_injective (h : Wide s r) (b : Bool) :
    Function.Injective (treeAt (d:=d) h b) := by
  intro x y he
  exact sites_unique h (congrArg (fun c : Full d s r => c.2.val) he)

theorem tree_bond (h : Wide s r) (b : Bool) (m : Twig d s r) (w : ℝ) :
    blockDist (treeAt h b ((timber d s r w).src m))
      (treeAt h b ((timber d s r w).dst m)) = 1 := by
  rw [blockDist,treeAt,treeAt,span_same]
  exact twig_unit m w

open Classical in
def arrows (h : Wide s r) (b : Bool) (m : Twig d s r) :=
  decide (∃ i, road (treeAt h b ((timber d s r 0).src m))
    (treeAt h b ((timber d s r 0).dst m)) i)

abbrev oriented (h : Wide s r) (d b : Bool) (w : ℝ) :=
  direct (timber d s r w) (arrows h b)

theorem tree_road (h : Wide s r) (b : Bool) (m : Twig d s r) (w : ℝ) :
    ∃ i : Axis d, road (treeAt h b ((oriented h d b w).src m))
      (treeAt h b ((oriented h d b w).dst m)) i.val := by
  classical
  obtain ⟨i,hi⟩ := unit_road (tree_bond h b m w)
  unfold oriented direct
  dsimp only
  rcases hi with hi|hi
  · have ha : arrows h b m = true := by unfold arrows; exact decide_eq_true ⟨i.val,hi⟩
    simp only [ha,ite_true]
    exact ⟨i,hi⟩
  have ha : arrows h b m ≠ true := by
    unfold arrows
    intro he
    obtain ⟨j,hj⟩ := of_decide_eq_true he
    exact road_order hi hj
  simp only [ite_eq_right ha]
  exact ⟨i,hi⟩

omit [NeZero s] [NeZero r] in
theorem duo_ne (e : Duo d s r) : pack e.val.1 ≠ pack e.val.2 := by
  intro he
  have hh := pack_injective he
  obtain ⟨i,hi⟩ := e.property.2
  rw [hh] at hi
  exact road_order hi hi

def forest (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (d b : Bool) : Island (Cell d s r) U where
  X := Wood d s r
  E := Twig d s r
  p := pack ∘ treeAt h b
  injective := pack_injective.comp (at_injective h b)
  f := oriented h d b w
  left := majority (Shaft (Arm d) s r) (Bud (Arm d) r)
  positive := direct_connected _ ((rods d s r).connected hw hu)
  two := direct_alternating _ ((rods d s r).alternating w)
  major := (majority_wins _ _).le

def pieces (h : Wide s r) (hu : 0 < U) (hw : 0 < w) :
    Plot d s r → Island (Cell d s r) U
  | .inl b => forest h hu hw d b
  | .inr (.inl e) => Tile.twin hu hw (duo_ne e)
  | .inr (.inr i) => Tile.isolated hu (pack i.val)

end Atlas

end Exciton
