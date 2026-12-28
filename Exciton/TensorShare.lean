module

public import Exciton.TensorProfile

/-! Uniform angular weight in a fixed interior filling interval, with no parity restriction. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

variable {N : Mat (Fixed X (m+1))} {P' : Mat (Fixed X (m+2))}

variable {ρ : ℝ}

theorem open_spin (hl : (Lᶜ.card:ℝ) + ρ*Fintype.card X ≤ m)
    (hr : (m:ℝ) + ρ*Fintype.card X ≤ L.card) (hp : 0 < ρ)
    (hsz : Lᶜ.card+1 < L.card) : Lᶜ.card < m ∧ m < L.card := by
  have hv : 0 < (Fintype.card X:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (show 0 < L.card by omega) (card_le_univ L)
  have hn := mul_pos hp hv
  exact ⟨by exact_mod_cast (show (Lᶜ.card:ℝ) < m by linarith),
    by exact_mod_cast (show (m:ℝ) < L.card by linarith)⟩

theorem share_bounds (hl : (Lᶜ.card:ℝ) + ρ*Fintype.card X ≤ m)
    (hr : (m:ℝ) + ρ*Fintype.card X ≤ L.card) (hp : 0 < ρ)
    (hsz : Lᶜ.card+1 < L.card) : ρ^2 ≤ share L m ∧ 2*share L m ≤ 1 := by
  have h₁ : (Lᶜ.card:ℝ)+2 ≤ L.card := by exact_mod_cast (show Lᶜ.card+2 ≤ L.card from hsz)
  have h₂ : (L.card:ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ L
  have h₃ : 0 ≤ (Lᶜ.card:ℝ) := Nat.cast_nonneg _
  have hn : 0 < ((L.card:ℝ)-Lᶜ.card)*(L.card-Lᶜ.card-1:ℝ) :=
    mul_pos (by linarith) (by linarith)
  have ht : 0 ≤ ρ*Fintype.card X := by positivity
  unfold share
  constructor
  · rw [le_div_iff₀ hn]
    calc
      _ ≤ ρ^2*((Fintype.card X:ℝ)*Fintype.card X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith)
          (by linarith) (Nat.cast_nonneg _)) (sq_nonneg _)
      _ = (ρ*Fintype.card X)*(ρ*Fintype.card X) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) ht (by linarith)
  rw [← mul_div_assoc,div_le_iff₀ hn]
  nlinarith [sq_nonneg ((L.card:ℝ)+Lᶜ.card-2*m),
    mul_nonneg (show 0 ≤ (L.card:ℝ)-Lᶜ.card-2 by linarith)
      (show 0 ≤ (L.card:ℝ)-Lᶜ.card by linarith)]

end Magnet

end Exciton
