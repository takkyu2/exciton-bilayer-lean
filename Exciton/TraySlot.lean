module

public import Exciton.GridTiled

/-! Packing two reflected strings of intervals into each axis of the cell. -/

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

abbrev Section (s r : ℕ) := Fin (4*r) × Fin (2*s-16)
abbrev Slot (s r : ℕ) := Bool × Section s r
variable {m₀ m₁ : Section s r} {z₀ z₁ : Slot s r}

def heightAt (m : Section s r) : ℤ := stride s m.1.val + 9 + m.2.val
def lateral (z : Slot s r) : ℤ :=
  if z.1 then heightAt z.2 else 1 - heightAt z.2

omit [NeZero s] [NeZero r] in
theorem in_window (m : Section s r) : window s m.1.val (heightAt m) := by
  rw [window,step,heightAt]
  have ht := m.2.isLt
  omega

omit [NeZero s] [NeZero r] in
theorem room_at (m : Section s r) : 9 ≤ heightAt m ∧ heightAt m ≤ reach s r - 8 := by
  obtain ⟨hl,hu⟩ := in_window m
  have hx : 0 ≤ stride s m.1.val := by unfold stride; positivity
  rw [stride_reach]
  have hy := grows s (show (m.1.val:ℤ)+1 ≤ 4*r by have := m.1.isLt; omega)
  omega

omit [NeZero s] [NeZero r] in
theorem segment_inj (he : heightAt m₀ = heightAt m₁) : m₀=m₁ := by
  have ht := one_box (in_window m₀) (in_window m₁) (by simp [he])
  have hi : m₀.1 = m₁.1 := Fin.ext (by omega)
  refine Prod.ext hi (Fin.ext ?_)
  rw [heightAt,heightAt,hi] at he
  omega

omit [NeZero s] [NeZero r] in
theorem lateral_live (z : Slot s r) : inner s (lateral z) ∧ |lateral z| ≤ reach s r := by
  have hx : inner s (heightAt z.2) := ⟨_,in_window z.2⟩
  have hh := room_at z.2
  rw [lateral,abs_eq_max_neg]
  split
  · exact ⟨hx,by omega⟩
  exact ⟨by simpa only [sub_eq_neg_add] using opposite hx,by omega⟩

omit [NeZero s] [NeZero r] in
theorem lateral_inj (he : lateral z₀ = lateral z₁) : z₀=z₁ := by
  have ha := room_at z₀.2
  have hb := room_at z₁.2
  unfold lateral at he
  refine Prod.ext ?_ (segment_inj ?_) <;> split_ifs at he <;>
    first | omega | simp_all

end Atlas

end Exciton
