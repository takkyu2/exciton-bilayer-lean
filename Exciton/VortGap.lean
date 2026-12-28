module

public import Exciton.VortMean

/-! Verify the winding and remainder hypotheses of the centered-loss theorem from the counting estimate. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {B : ℕ} {D R : ℝ} {P Q S : Packet N}

variable {F G : List (ℕ × Packet N)} {L M : List (Packet N)} {W : List (Packet N) → Prop}

variable {A : ι → ℝ} {Λ : ℝ} {b : ι → Point N → ℝ} {q : Faces N}
    {u : Point N → ι → ℝ} {p w : Wind N}

variable {c : ι → ℝ} {v : ι → ℤ}

open Glaze

structure ColdEnough (B : ℕ) (D Λ : ℝ) : Prop where
  start : 32 ≤ B
  positive : 0 < Λ
  large : 10^22*((B:ℝ)+1) ≤ Λ^2
  marked : 10^14*((B:ℝ)+1) ≤ D

theorem ColdEnough.square (h : ColdEnough B D Λ) : 32768 ≤ Λ^2 := by
  linarith only [h.large,Nat.cast_nonneg (α:=ℝ) B]

theorem ColdEnough.rise (h : ColdEnough B D Λ) (ha : Coeff A) (hb : broad N)
    (p : Wind N) (v : ι → ℤ) :
    256 * (∑ i, (origin A Λ (whole A N p) i + (v i:ℝ))^2) ≤
      ‖whole A N (p + winding A N Λ v)‖^2/32 := by
  have ht := winding_floor ha h.positive hb p v
  have hg := mul_le_mul_of_nonneg_right h.square
    (sum_nonneg (s:=univ) (fun i _ => sq_nonneg (origin A Λ (whole A N p) i + (v i:ℝ))))
  linarith only [ht,hg,sq_nonneg ‖whole A N (p + winding A N Λ v)‖]

def lattice {J : Type} (A : ι → ℝ) (Λ : ℝ) (p : J → Wind N)
    (z : J × (ι → ℤ)) := p z.1 + winding A N Λ z.2

def offsets {J : Type} (A : ι → ℝ) (Λ : ℝ) (p : J → Wind N) :=
  fun i => origin A Λ (whole A N (p i))

theorem ColdEnough.gap {J : Type} (h : ColdEnough B D Λ) (ha : Coeff A) (hb : broad N)
    (j₀ : J) (p : J → Wind N) (e : J → ℝ)
    (hp : p j₀ = 0) (he : e j₀ = 0)
    (hg : ∀ j, j ≠ j₀ → ∃ n P, Good B n D R P ∧ e j = P.fee ∧
      realizes (recover A Λ (p j)) P.val.1 univ) :
    Gap j₀ (whole A N ∘ lattice A Λ p) e (offsets A Λ p) := by
  refine ⟨by simp [lattice,hp,winding_zero],he,by simp [offsets,hp,origin_zero],?_,?_⟩
  · intro w
    have ht := h.rise ha hb (p j₀) w
    rw [hp,map_zero,origin_zero] at ht
    simp only [Pi.zero_apply,zero_add] at ht
    simp only [Function.comp_apply,lattice,hp,zero_add]
    linarith only [ht,sq_nonneg ‖whole A N (winding A N Λ w)‖]
  intro j hj w
  obtain ⟨m,P,hu,hf,hr⟩ := hg j hj
  have hq : realizes (recover A Λ (whole A N (p j + winding A N Λ w))) P.val.1 univ := by
    intro x hx i k
    rw [recover_winding ha h.positive,hr x hx]
  have hh := hu.projected_fee h.start ha h.positive h.large h.marked hq
  rw [hf]
  simp only [Function.comp_apply,lattice,offsets]
  linarith only [hh,h.rise ha hb (p j) w,Nat.cast_nonneg (α:=ℝ) m,
    sq_nonneg ‖whole A N (p j + winding A N Λ w)‖]

end Exciton.Boreas.Vortex
