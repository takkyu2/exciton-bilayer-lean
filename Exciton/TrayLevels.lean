module

public import Exciton.TrayGeometry

/-! The same cell has room in its canonical multiplet for the entire filling interval. -/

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

open Reservoir
variable {l' : Lone d s r} {ω : ℝ}

theorem open_levels (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (d : Bool) :
    (plan h hu hw d).first + Fintype.card (Lone d s r) ≤ (plan h hu hw d).last := by
  let D := plan h hu hw d
  let extra : Plot d s r → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))
  have hx : ∑ i : Plot d s r, extra i = Fintype.card (Lone d s r) := by
    simp [Plot,Fintype.sum_sum_type,extra]
  rw [← hx,Layout.first,Layout.last,← sum_add_distrib]
  apply sum_le_sum
  rintro (b|p|l) _
  · exact (D.piece (.inl b)).major
  · exact (D.piece (.inr (.inl p))).major
  change ((univ : Finset Unit)ᶜ.card + 1) ≤ (univ : Finset Unit).card
  decide

theorem broad (h : Wide s r) (hU : 0 < U) (ht : 0 < w) (hw : 0 < ω) (ho : ω ≤ 1/2)
    (hs : 32 ≤ ω*s) (d : Bool) :
    ((plan h hU ht d).first:ℝ) < ω * Fintype.card (Cell d s r) := by
  let D := plan h hU ht d
  have ha : (D.first:ℝ) + D.last = Fintype.card (Cell d s r) := by
    exact_mod_cast Tile.complement D
  have he : (D.first:ℝ) + Fintype.card (Lone d s r) ≤ D.last := by
    exact_mod_cast open_levels h hU ht d
  have hf := filled_cell h hw ho hs d
  have hh : 0 < (Fintype.card (Cell d s r):ℝ) := by exact_mod_cast Fintype.card_pos
  change (D.first:ℝ) < _
  linarith [mul_pos hw hh]

open Classical in
def motifHop (h : Wide s r) (w v : ℝ) (e : Edge (side (d:=d) s r)) :=
  if (e.1 e.2).val + 1 ≠ side s r e.2 ∧ who h (tip e) = who h e.1 then w else v

theorem motif_eq (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (d : Bool) (v : ℝ) :
    motifHop (d:=d) h w v = Tile.weights (plan h hu hw d) w v := by
  funext e
  unfold motifHop Tile.weights Tile.inside
  simp only [plan]
  split_ifs <;> rfl

end Atlas

end Exciton
