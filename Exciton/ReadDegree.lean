module

public import Exciton.ReadSupport

/-! There are at most 72 incident event labels per cell and two audible letters per event. -/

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

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}


open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}
open Census

theorem reach_count (d : Bool) : Fintype.card (Reach d) ≤ 12 := by
  apply (Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun x : Axis d × Bool × Bool =>
    acrossFace x.2.1 x.2.2 x.1))).trans
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  have := dim_le d
  omega

def incident (o : Point N) (p : Fin n' × Bool × Reach d × Note) : Beats (Event N) n' :=
  (p.1, (if p.2.1 then o else o - Torus.unit N p.2.2.1.val.1),p.2.2)

theorem ear_size (o : Point N) (n : ℕ) : (ear n o).card ≤ n * 72 := by
  have he : ear n o ⊆ univ.image (incident (n':=n) o) := by
    rintro ⟨k,o',v,j⟩ hp
    rcases (hears_iff ..).mp hp with h | h
    · change o = o' at h
      exact mem_image.mpr ⟨(k,true,v,j),mem_univ _,by simp [incident,h]⟩
    · change o = o' + Torus.unit N v.val.1 at h
      exact mem_image.mpr ⟨(k,false,v,j),mem_univ _,by simp [incident,h]⟩
  apply ((card_le_card he).trans card_image_le).trans
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_prod,Fintype.card_option,Fintype.card_bool]
  exact Nat.mul_le_mul_left n (by have := reach_count d; omega)

include hN in
theorem ends_only {R : Type} [CommMonoid R] (H : Point N → Option Letter → R)
    (h0 : ∀ o, H o none = 1) (e : Event N) :
    (∏ o, H o (hear o e)) =
    H (origin e) (some (firstLetter e.2.1.val.2.1 e.2.2)) *
    H (arrival e) (some (lastLetter e.2.1.val.2.2 e.2.2)) := by
  have ht := no_return hN e
  have hh : ∏ o ∈ ({origin e,arrival e}:Finset (Point N)), H o (hear o e) =
      ∏ o, H o (hear o e) := by
    refine prod_subset (subset_univ _) fun o _ ho => ?_
    simp only [mem_insert,mem_singleton,not_or] at ho
    simp [hear,ho.1,ho.2,h0]
  rw [← hh,prod_insert (by simp [Ne.symm ht]),prod_singleton]
  simp [hear,ht]

end Atlas

end Exciton
