module

public import Exciton.VortReady

/-! The separation estimate is stable when multiple stopping times share one generation. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {B k : ℕ} {D R Λ : ℝ} {A : ι → ℝ} {P : Packet N}
variable {b : Edges N} {u : Point N → ι → ℝ}
variable {F G H : List (ℕ × Packet N)} {L M : List (Packet N)} {Q : Packet N}
    {f : Raw N → ℝ} {v : Raw N} {q : Faces N}

abbrev Row (F : List (ℕ × Packet N)) := Fin F.length
def packAt (F : List (ℕ × Packet N)) (i : Row F) := (F.get i).2
def stepAt (F : List (ℕ × Packet N)) (i : Row F) := (F.get i).1
def genAt (F : List (ℕ × Packet N)) (i : Row F) := generation (stepAt F i)

variable {c : Row F → Point N} {e : Row F → Edges N}


theorem Frozen.stage (h : Frozen B (lastStage N) D R F) (hc : Cold B D R Λ) (i : Row F) :
    2100000 ≤ stepAt F i ∧ stepAt F i < lastStage N :=
  ⟨hc.late.trans (h.ready _ (F.get_mem i)).1.1,h.early _ (F.get_mem i)⟩

theorem Frozen.spaced (h : Frozen B n D R F) {i j : Row F} (hne : i ≠ j)
    (hx : x ∈ (packAt F i).sites) (hy : y ∈ (packAt F j).sites) :
    256*scale (min (stepAt F i) (stepAt F j)) < distance x y := by
  unfold stepAt
  have hu := List.pairwise_iff_get.mp h.apart
  rcases lt_or_gt_of_ne hne with h'|h'
  · have he := hu i j h'
    rw [min_eq_right he.1,rev]
    exact he.2 _ hy _ hx
  have he := hu j i h'
  rw [min_eq_left he.1]
  exact he.2 _ hx _ hy

theorem Frozen.clearance (h : Frozen B (lastStage N) D R F) (hc : Cold B D R Λ)
    {i j : Row F} (hne : i ≠ j) (hj : genAt F i ≤ genAt F j)
    (hx : x ∈ (packAt F i).sites) (hy : y ∈ (packAt F j).sites) :
    gap (clock (genAt F i)) ≤ distance x y := by
  have ha : 2100000 ≤ min (stepAt F i) (stepAt F j) :=
    le_min (h.stage hc i).1 (h.stage hc j).1
  have he := gap_scale ha
  unfold genAt at hj
  rw [generation_mono.map_min,min_eq_left hj] at he
  exact he.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 256)).trans
    (h.spaced hne hx hy).le)

theorem Frozen.away (h : Frozen B (lastStage N) D R F) (hc : Cold B D R Λ)
    {i j : Row F} (hj : genAt F i < genAt F j)
    (hx : x ∈ (packAt F i).sites) (hy : y ∈ (packAt F j).sites) :
    rad (clock (genAt F i))+1 < distance x y := by
  have he := h.clearance hc (show i ≠ j by rintro rfl; exact lt_irrefl _ hj) hj.le hx hy
  have := (gap_big _).trans he
  have := rad_pos (clock (genAt F i))
  omega

end Exciton.Boreas.Vortex
