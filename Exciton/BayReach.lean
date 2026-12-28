module

public import Exciton.BaySimple

/-! Every nominal channel has a physical nearest-neighbor witness. -/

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

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

abbrev building (h : Wide s r) (hu : 0 < U) (hw : 0 < w)
    (N : Axis d → ℕ) [∀ i, NeZero (N i)] := Tile.stack (plan h hu hw d) N

def Along (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (a c : Place s r N) :=
  ∃ (x : ((building h hu hw N).piece a).X) (y : ((building h hu hw N).piece c).X)
    (i : Axis d), tip (((building h hu hw N).piece a).p x,i) =
      ((building h hu hw N).piece c).p y

theorem face_reached (h : Wide s r) (i : Axis d) (ha : acrossFace b u i) :
    ∃ x y : Wood d s r, border (treeAt h b x) (treeAt h u y) i := by
  unfold acrossFace at ha
  split at ha
  next hi =>
    obtain ⟨rfl,rfl⟩ := ha
    rw [show i=yDir d from Subtype.ext hi]
    exact ⟨_,_,(axial_pair h).mpr ⟨rfl,rfl,rfl,true,rfl⟩⟩
  next hi =>
    exact ⟨_,_,(side_pair h hi).mpr ⟨ha,rfl,rfl⟩⟩

theorem reaches (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (v : Channel s r N) :
    Along h hu hw (source v) (target v) := by
  rcases v with o|⟨o,⟨⟨i,b,u⟩,hi⟩⟩|⟨o,z⟩
  · let x : Wood d s r := .inl (.inl none)
    refine ⟨x,x,yDir d,?_⟩
    exact (go (o:=o) (o':=o) (c:=treeAt h false x) (c':=treeAt h true x) _).mpr
      (.inl ⟨rfl,(mirror_only h _).mpr ⟨rfl,by simp [x,core],rfl⟩⟩)
  · obtain ⟨x,y,hb⟩ := face_reached h i hi
    refine ⟨x,y,i,?_⟩
    exact (go (o:=o) (o':=tip (o,i)) i).mpr (.inr ⟨rfl,hb⟩)
  refine ⟨(),(),z.2.val.2,?_⟩
  exact (via_atom h (o:=o) (o':=o) (l:=(beginAt z.1 z.2).val)
    (c:=(endAt z.1 z.2).val.val) z.2.val.2).mpr ⟨rfl,short_edge z⟩

end Atlas

end Exciton
