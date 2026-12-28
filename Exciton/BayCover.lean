module

public import Exciton.BayReach

/-! All physical steps between distinct mobile components belong to the listed channels. -/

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

theorem face_permitted (h : Wide s r) (i : Axis d)
    (hb : border (treeAt h b x) (treeAt h u y) i) : acrossFace b u i := by
  unfold acrossFace
  split
  next hi =>
    rw [show i=yDir d from Subtype.ext hi] at hb
    exact ⟨((axial_pair h).mp hb).1,((axial_pair h).mp hb).2.1⟩
  next hi => exact ((side_pair h hi).mp hb).1

theorem covered (ha : mobile a₂.1) (hc : mobile a₃.1)
    (hne : a₂ ≠ a₃) (hr : Along h hu hw a₂ a₃) :
    ∃ v, source v = a₂ ∧ target v = a₃ := by
  obtain ⟨x,y,i,hi⟩ := hr
  rcases a₂ with ⟨b|e|l,o⟩ <;> rcases a₃ with ⟨u|f|l',o'⟩
  all_goals try exact False.elim ha
  all_goals try exact False.elim hc
  · change tip (atCell o (treeAt h b x),i) = atCell o' (treeAt h u y) at hi
    rcases (go i).mp hi with ⟨rfl,hi⟩|⟨rfl,hi⟩
    · cases b <;> cases u
      · exact (hne rfl).elim
      · exact ⟨.inl o,rfl,rfl⟩
      · exact (no_descent h i hi).elim
      exact (hne rfl).elim
    exact ⟨.inr (.inl (o,⟨(i,b,u),face_permitted h i hi⟩)),rfl,rfl⟩
  · exact (no_tree_atom h (o:=o) (o':=o') (l:=l') (b:=b) (x:=x) i hi).elim
  · exact (no_atom_tree h (o:=o) (o':=o') (l:=l) (b:=u) (x:=y) i hi).elim
  change tip (atCell o l.val,i) = atCell o' l'.val at hi
  obtain ⟨rfl,ht⟩ := (via_atom h i).mp hi
  obtain ⟨z,hz⟩ := (local_exact h).2 ⟨(l,i),l',ht⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (congrArg Subtype.val hz)
  change (beginAt z.1 z.2).val = l at h₁
  change z.2.val.2 = i at h₂
  have he := short_edge z
  rw [h₁,h₂,ht] at he
  have hf : (endAt z.1 z.2).val = l' := Subtype.ext (pack_injective he.symm)
  exact ⟨.inr (.inr (o,z)),by simp only [source,h₁],by simp only [target,hf]⟩

end Atlas

end Exciton
