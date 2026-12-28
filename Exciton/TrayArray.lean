module

public import Exciton.TraySlot

/-! An injection of a product of intervals into the physical singleton sites of the cell. -/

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

variable {f₀ f₁ : Axis d → Slot s r}

def slotZ (f : Axis d → Slot s r) : ℤ :=
  if hd : d=true then lateral (f ⟨.z,.inr hd⟩) else 0

def slotPoint (f : Axis d → Slot s r) : Spot :=
  ⟨lateral (f (xDir d)),heightAt (f (yDir d)).2,slotZ f⟩

omit [NeZero s] [NeZero r] in
theorem slot_in (f : Axis d → Slot s r) : Fits d s r (slotPoint f) ∧ live d s (slotPoint f) := by
  obtain ⟨hx,hx'⟩ := lateral_live (f (xDir d))
  have ht := room_at (f (yDir d)).2
  have hy : inner s (slotPoint f).y := ⟨_,in_window _⟩
  refine ⟨⟨hx',?_,?_,?_,?_⟩,hx,hy,?_⟩
  · unfold slotPoint; dsimp only; omega
  · unfold slotPoint; dsimp only; omega
  · change |slotZ f| ≤ _
    unfold slotZ
    split
    · exact (lateral_live _).2
    simpa using extent s r
  · intro hc
    simp [slotPoint,slotZ,hc]
  intro hc
  change inner s (slotZ f)
  rw [slotZ,dite_eq_left hc]
  exact (lateral_live _).1

def placeSlot (f : Axis d → Slot s r) : Lone d s r :=
  ⟨((f (yDir d)).1,⟨slotPoint f,(slot_in f).1⟩),.inl (slot_in f).2⟩

omit [NeZero s] [NeZero r] in
theorem place_inj : Function.Injective (placeSlot (d:=d) (s:=s) (r:=r)) := by
  intro f g he
  have ht : slotPoint f = slotPoint g := congrArg (fun l : Lone d s r => l.val.2.val) he
  have hc : (f (yDir d)).1 = (g (yDir d)).1 := congrArg (fun l : Lone d s r => l.val.1) he
  funext ⟨i,hi⟩
  cases i
  · exact lateral_inj (congrArg Spot.x ht)
  · exact Prod.ext hc (segment_inj (congrArg Spot.y ht))
  have hh : d=true := hi.resolve_left (by simp)
  have hz : slotZ f = slotZ g := congrArg Spot.z ht
  rw [slotZ,slotZ,dite_eq_left hh,dite_eq_left hh] at hz
  exact lateral_inj hz

theorem many_lone (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] :
    (8*r*(2*s-16)) ^ Fintype.card (Axis d) ≤ Fintype.card (Lone d s r) := by
  have ht := Fintype.card_le_of_injective _ (place_inj (d:=d) (s:=s) (r:=r))
  have hh : Fintype.card (Slot s r) = 8*r*(2*s-16) := by
    simp only [Slot,Section,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  rw [Fintype.card_fun,hh] at ht
  exact ht

end Atlas

end Exciton
