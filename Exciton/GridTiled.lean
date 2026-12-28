module

public import Exciton.GridInduction

/-! The complete nearest-neighbor cell, with a unique representative for every strong edge. -/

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

theorem oriented_inj (h : Wide s r) (d b : Bool) (w : ℝ) {m n : Twig d s r}
    (hs : (oriented h d b w).src m = (oriented h d b w).src n)
    (hd : (oriented h d b w).dst m = (oriented h d b w).dst n) : m=n := by
  have hm := twig_order w m
  have hn := twig_order w n
  cases he : arrows h b m <;> cases hf : arrows h b n <;>
    simp [oriented,direct,he,hf] at hs hd
  · exact simple_tree (rods d s r) w hd hs
  · exact (hm.2 (hs.symm ▸ hn.1)).elim
  · exact (hn.2 (hs ▸ hm.1)).elim
  exact simple_tree (rods d s r) w hs hd

theorem woodland (h : Wide s r) (d b : Bool) (w : ℝ) (x y : Wood d s r) (i : Axis d)
    (he : follows (pack (treeAt h b x)) (pack (treeAt h b y)) i) :
    nextTo (oriented h d b w) x y := by
  have hh := road_unit ((open_step i).mpr he)
  rw [blockDist,treeAt,treeAt,span_same] at hh
  apply direct_next
  rcases induced h (on_map x) (on_map y) hh with ⟨e,hs,hd⟩|⟨e,hs,hd⟩
  · exact ⟨e,.inl ⟨sites_unique h hs,sites_unique h hd⟩⟩
  exact ⟨e,.inr ⟨sites_unique h hd,sites_unique h hs⟩⟩

theorem trees_exact (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (d b : Bool) :
    Induced (forest h hu hw d b) w := by
  refine ⟨?_,fun m => rfl,fun _ _ => oriented_inj h d b w,woodland h d b w⟩
  intro m
  obtain ⟨i,hi⟩ := tree_road h b (d:=d) m w
  exact ⟨i,(open_step i).mp hi⟩

omit [NeZero s] [NeZero r] in
theorem no_loop (a : Cell d s r) (i : Axis d) (he : follows a a i) : False :=
  road_order ((arc _).mp he) ((arc _).mp he)

omit [NeZero s] [NeZero r] in
theorem dimers_exact (hu : 0 < U) (hw : 0 < w) (e : Duo d s r) :
    Induced (Tile.twin hu hw (duo_ne e)) w := by
  refine ⟨?_,fun _ => rfl,fun m n _ _ => Subsingleton.elim (α:=Unit) m n,?_⟩
  · intro m
    obtain ⟨i,hi⟩ := e.property.2
    exact ⟨⟨i,road_lit hi⟩,(open_step _).mp hi⟩
  change ∀ x y : Bool, ∀ i, _ → nextTo (Tile.pairNet w) x y
  intro x y i he
  cases x <;> cases y
  · exact (no_loop _ _ he).elim
  · exact ⟨(),.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(),.inr ⟨rfl,rfl⟩⟩
  exact (no_loop _ _ he).elim

omit [NeZero s] [NeZero r] in
theorem singles_exact (hu : 0 < U) (w : ℝ) (l : Lone d s r) :
    Induced (Tile.isolated hu (pack l.val)) w := by
  refine ⟨fun m => Empty.elim m,fun m => Empty.elim m,fun m => Empty.elim m,?_⟩
  intro x y i he
  exact (no_loop (pack l.val) i he).elim

theorem exact_plan (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (j : Plot d s r) :
    Induced ((plan h hu hw d).piece j) w := by
  rcases j with b|e|l
  · exact trees_exact h hu hw d b
  · exact dimers_exact hu hw e
  exact singles_exact hu w l

def complete (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (d : Bool) :
    Tile.Tiling (plan h hu hw d) w :=
  Induced.tiling (exact_plan h hu hw)

end Atlas

end Exciton
