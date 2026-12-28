module

public import Exciton.BayEntries

/-! The three microscopic contact matrices are precisely the central mirror, face matrix, and singleton. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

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

variable {j₂ : BayPair h hu hw N} {g₀ : BayEdge h hu hw N} {hN : ∀ i, 3 ≤ N i}

theorem mirror_table (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i)
    (o : Point N) : table h hu hw hN (.inl o) = mirror h d := by
  classical
  ext x y
  rw [table_entry,mirror,Matrix.of_apply]
  apply if_congr _ rfl rfl
  apply exists_congr
  intro i
  change tip (atCell o (treeAt h false x),i) = atCell o (treeAt h true y) ↔ _
  rw [go,open_step]
  simp only [moved hN o i,false_and,or_false,true_and]
  rfl

theorem outer_table (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i)
    (o : Point N) (v : Reach d) :
    table h hu hw hN (.inr (.inl (o,v))) = links h v.val.2.1 v.val.2.2 v.val.1 := by
  classical
  ext x y
  rw [table_entry,links,Matrix.of_apply]
  apply if_congr _ rfl rfl
  change (∃ i, tip (atCell o (treeAt h v.val.2.1 x),i) =
    atCell (tip (o,v.val.1)) (treeAt h v.val.2.2 y)) ↔ _
  constructor
  · rintro ⟨i,hi⟩
    rcases (go i).mp hi with ⟨he,_⟩|⟨he,ha⟩
    · exact (moved hN o _ he.symm).elim
    obtain rfl : i=v.val.1 := (Prod.mk.inj (Winding.separate hN he rfl)).2
    exact ha
  exact fun he => ⟨v.val.1,(go _).mpr (.inr ⟨rfl,he⟩)⟩

theorem atom_table (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i)
    (o : Point N) (z : SmallEdge d s r) :
    table h hu hw hN (.inr (.inr (o,z))) = (1 : Mat Unit) := by
  classical
  ext x y
  rw [table_entry,ite_eq_left]
  · exact (Matrix.one_apply_eq (α:=ℂ) ()).symm
  exact ⟨z.2.val.2,(via_atom h (o:=o) (o':=o) (l:=(beginAt z.1 z.2).val)
    (c:=(endAt z.1 z.2).val.val) z.2.val.2).mpr ⟨rfl,short_edge z⟩⟩

end Atlas

end Exciton
