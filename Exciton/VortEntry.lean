module

public import Exciton.VortEntropy

/-! The alphabet with all integer face values and all independent marked shifts. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Glaze
variable {C : Type} [Fintype C] {D R Λ : ℝ} {A : ι → ℝ}

variable (d : Ink ι C D R)


def Ink.draw (hd : Fintype.card ι ≤ 3) : Draw (Entry ι C) where
  blank := d.emptyEntry
  turn := Equiv.prodCongr (Equiv.neg _) d.turn
  flip := by simp [Ink.emptyEntry,d.fixed]
  weight u := d.weight u.2
  pos _ := d.pos _
  unit := d.unit
  even t := d.even t.2
  pay := d.price
  room := d.price_sum hd

def Ink.atSite (x : Point N) (u : Entry ι C) : Raw N :=
  (Pi.single x u.1,Pi.single x (d.write u.2))

theorem Ink.local_mag (x : Point N) (u : Entry ι C) :
    mag (d.atSite x u).1 = squares u.1 := by
  rw [mag,sum_eq_single x]
  · simp [Ink.atSite,squares]
  · intro y _ h; simp [Ink.atSite,Pi.single_eq_of_ne h]
  simp

def Ink.palette (N : ι → ℕ) [∀ i, NeZero (N i)] (hd : Fintype.card ι ≤ 3) :
    Palette N (Entry ι C) D R where
  toDraw := d.draw hd
  raw := d.atSite
  tags u := d.tags u.2
  zero x := by simp [Ink.atSite,Ink.draw,Ink.emptyEntry,d.zero]
  neg x t := by
    apply Prod.ext <;> funext y <;> by_cases he : y = x
    all_goals first | subst y; simp [Ink.atSite,Ink.draw,d.odd] |
      simp [Ink.atSite,Pi.single_eq_of_ne he]
  off x u y h := by simp [Ink.atSite,Pi.single_eq_of_ne h]
  bounded x u y i := by
    by_cases he : y = x
    · subst y; simpa [Ink.atSite] using d.cap u.2 i
    have hr := (abs_nonneg _).trans (d.cap u.2 i)
    simpa [Ink.atSite,Pi.single_eq_of_ne he]
  heavy x u h := by rw [d.local_mag]; exact d.heavy h
  price x u _ := by rw [d.local_mag]; exact le_rfl

end Exciton.Boreas.Vortex
