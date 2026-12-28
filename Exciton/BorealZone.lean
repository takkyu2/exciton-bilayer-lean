module

public import Exciton.BorealScreen
public import Exciton.BorealAlgebra

/-! The subspaces of closed and of closed and solenoidal backgrounds. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}


def zone (A : ι → ℝ) (S : Finset (Point N)) : Submodule ℝ (Wind N) where
  carrier := {p | ∀ x ∈ S, ClosedAt A p x}
  zero_mem' := fun _ _ => closed_zero ..
  add_mem' hp hq := fun x hx => (hp x hx).add (hq x hx)
  smul_mem' a _ hp := fun x hx => (hp x hx).smul a

def still (A : ι → ℝ) (S : Finset (Point N)) : Submodule ℝ (Wind N) where
  carrier := {p | Calm A S p}
  zero_mem' := fun _ _ => ⟨closed_zero ..,by simp [divg,bd,mainCol]⟩
  add_mem' hp hq := fun x hx => ⟨(hp x hx).1.add (hq x hx).1,
    by rw [div_add,(hp x hx).2,(hq x hx).2,add_zero]⟩
  smul_mem' a _ hp := fun x hx => ⟨(hp x hx).1.smul a,
    by rw [div_smul,(hp x hx).2,mul_zero]⟩

section
omit [∀ i, NeZero (N i)]

theorem calm_iff : p ∈ still A S ↔ Calm A S p := Iff.rfl

theorem still_zone (A : ι → ℝ) (S : Finset (Point N)) : still A S ≤ zone A S :=
  fun _ h x hx => (h x hx).1

omit [Fintype ι] in
theorem zone_inc (A : ι → ℝ) (hs : S ⊆ T) : zone A T ≤ zone A S :=
  fun _ h x hx => h x (hs hx)

theorem still_inc (A : ι → ℝ) (hs : S ⊆ T) : still A T ≤ still A S :=
  fun _ h x hx => h x (hs hx)

omit [Fintype ι] in
theorem grad_zone (A : ι → ℝ) (u : Point N → ℝ) (S : Finset (Point N)) :
    grad A u ∈ zone A S := fun _ _ => grad_closed ..

end

def projected (A : ι → ℝ) (S : Finset (Point N)) := screen (still A S)

theorem projected_calm (A : ι → ℝ) (S : Finset (Point N)) (p : Wind N) :
    Calm A S (projected A S p) := screen_mem (still A S) p

theorem projected_mirror (A : ι → ℝ) (S : Finset (Point N)) :
    Mirror (projected A S) := screen_mirror _

end Exciton.Boreas
