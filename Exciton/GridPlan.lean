module

public import Exciton.GridForest

/-! The full induced decomposition is a layout, with no uncovered boundary vertices. -/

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

omit [NeZero s] [NeZero r] in
theorem unpack_pack (c : Full d s r) : unpack (pack c) = c := pack_injective (pack_unpack _)

theorem tree_owned (h : Wide s r) (b : Bool) :
    (∃ x : Wood d s r, treeAt h b x = c) ↔ owns c (.inl b) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨rfl,mapped h (on_map x)⟩
  rintro ⟨he,hs⟩
  obtain ⟨x,hx⟩ := (ink h c.2.property).mp hs
  exact ⟨x,Prod.ext he.symm (Subtype.ext hx)⟩

theorem plot_range (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (j : Plot d s r) (a : Cell d s r) :
    a ∈ Set.range (pieces h hu hw j).p ↔ who h a = j := by
  rw [← owns_iff]
  obtain ⟨c,rfl⟩ := (lookup d s r).surjective a
  change pack c ∈ _ ↔ owns (unpack (pack c)) j
  rw [unpack_pack]
  rcases j with b|e|i
  · change (∃ x : Wood d s r, pack (treeAt h b x) = pack c) ↔ _
    simp only [pack_injective.eq_iff]
    exact tree_owned h b
  · change (∃ z : Bool, (if z then pack e.val.2 else pack e.val.1) = pack c) ↔ inPair c e
    simp [inPair,pack_injective.eq_iff,eq_comm]
  change (∃ _ : Unit, pack i.val = pack c) ↔ c=i.val
  simp [pack_injective.eq_iff,eq_comm]

def plan (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (d : Bool) :
    Layout (Plot d s r) (Cell d s r) U where
  piece := pieces h hu hw
  label := who h
  range := plot_range h hu hw

end Atlas

end Exciton
