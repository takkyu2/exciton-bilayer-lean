module

public import Exciton.RimRates
public import Exciton.TrayFull
public import Exciton.WindingRow
public import Exciton.CellPerimeter

/-! A physical step in local coordinates. A singleton cannot cross a face in either direction. -/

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

abbrev Sites (s r : ℕ) (N : Axis d → ℕ) := Box (side s r) N

def atCell (o : Point N) (c : Full d s r) : Sites s r N :=
  (coordinates (side s r) N).symm (pack c,o)

omit [NeZero s] [NeZero r] in
theorem local_of (o : Point N) (c : Full d s r) :
    within (side s r) N (atCell o c) = pack c ∧ cell (side s r) N (atCell o c) = o :=
  Prod.mk.inj ((coordinates (side s r) N).apply_symm_apply (pack c,o))

omit [NeZero s] [NeZero r] in
theorem go (i : Axis d) : tip (atCell o c,i) = atCell o' c' ↔
    (o=o' ∧ road c c' i.val) ∨ (tip (o,i)=o' ∧ border c c' i) := by
  have he := local_of o c
  have hf := local_of o' c'
  rw [← (coordinates (side s r) N).injective.eq_iff]
  change (within (side s r) N (tip (atCell o c,i)),cell (side s r) N (tip (atCell o c,i))) =
    (within (side s r) N (atCell o' c'),cell (side s r) N (atCell o' c')) ↔ _
  rw [Prod.mk.injEq,and_comm]
  simp only [cell_tip,internal_value,boundary_iff,he.1,he.2,hf.1,hf.2,open_step i,border]
  split <;> rename_i ha <;> simp [ha]

omit [NeZero r] in
theorem into_wall (h : Wide s r) (i : Axis d) : ¬border c l.val i := by
  rintro ⟨ha,hb⟩
  have hh := congrArg (fun y : Cell d s r => (y i).val) hb
  rw [tip_dir,Plane.plus_one_val,ite_eq_left ha] at hh
  exact (tray_guard h l i).1.ne hh

omit [NeZero r] in
theorem via_atom (h : Wide s r) (i : Axis d) :
    tip (atCell o l.val,i) = atCell o' c ↔ o=o' ∧ tip (pack l.val,i) = pack c := by
  rw [go,open_step,border]
  simp [(tray_guard h l i).2.ne]

omit [NeZero r] in
theorem no_tree_atom (h : Wide s r) (i : Axis d) :
    tip (atCell o (treeAt h b x),i) ≠ atCell o' l.val := by
  rw [Ne,go]
  rintro (⟨_,he⟩|⟨_,he⟩)
  · apply tray_forest h (l:=l) (x:=x) (b:=b)
    have hf := road_unit he
    rw [block_dist] at hf ⊢
    simpa only [abs_sub_comm (level l.val _) (level (treeAt h b x) _)] using hf
  exact into_wall h i he

omit [NeZero r] in
theorem no_atom_tree (h : Wide s r) (i : Axis d) :
    tip (atCell o l.val,i) ≠ atCell o' (treeAt h b x) := by
  rw [Ne,go]
  rintro (⟨_,he⟩|⟨_,he⟩)
  · exact tray_forest h (road_unit he)
  exact (tray_guard h l i).2.ne he.1

end Atlas

end Exciton
