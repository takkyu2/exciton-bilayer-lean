module

public import Exciton.FrozenInsert

/-! Explicit positive lower coefficients for a bounded number of occupancy selections and neighbouring spin shifts. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {Q : Mat (Fock Z)}

def quota (p K : ℕ) (w : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => stepFloor p K w (quota p K w n) / (2*(K+1:ℝ))

theorem quota_pos (p K : ℕ) (w : ℝ) (n : ℕ) : 0 < quota p K w n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact div_pos (stepFloor_pos p K w ih) (by positivity)

theorem quota_move (p K : ℕ) (w : ℝ) (n : ℕ) :
    quota p K w (n+1) ≤ stepFloor p K w (quota p K w n) :=
  div_le_self (stepFloor_pos p K w (quota_pos ..)).le (by linarith [Nat.cast_nonneg (α:=ℝ) K])

theorem quota_choose (p K : ℕ) (hw : 0 ≤ w) (n : ℕ) :
    2*(K+1:ℝ)*quota p K w (n+1) ≤ quota p K w n := by
  rw [quota,mul_div_cancel₀ _ (by positivity : 2*(K+1:ℝ) ≠ 0)]
  exact stepFloor_le _ _ hw (quota_pos ..)

theorem quota_anti (p K : ℕ) (hw : 0 ≤ w) : Antitone (quota p K w) :=
  antitone_nat_of_succ_le fun n => (quota_move p K w n).trans (stepFloor_le _ _ hw (quota_pos ..))

def floorCost (p K d : ℕ) (γ b x : ℝ) :=
  2*(2*((p:ℝ)*K))*reserveCost K d γ b x + 2*ceiling p K d γ b*(1+x)

def budgetFloor (p K d : ℕ) (γ b x : ℝ) (n : ℕ) :=
  quota p K (reserveCost K d γ b x) n

def affordable (p K d : ℕ) (γ b β t : ℝ) (n : ℕ) :=
  floorCost p K d γ b (β*t^2) ≤ β*(γ/2)*budgetFloor p K d γ b (β*t^2) n

theorem floor_pos (p K d : ℕ) (γ b x : ℝ) (n : ℕ) :
    0 < budgetFloor p K d γ b x n := quota_pos ..

theorem reserve_ge (K d : ℕ) (b : ℝ) (hg : 0 < γ) (hx : 0 ≤ x) :
    0 ≤ reserveCost K d γ b x := by unfold reserveCost; positivity

theorem floor_anti (p K d : ℕ) (b : ℝ) (hg : 0 < γ) (hx : 0 ≤ x) :
    Antitone (budgetFloor p K d γ b x) := quota_anti _ _ (reserve_ge K d b hg hx)

theorem affordable.mono (h : affordable p K d γ b β t n)
    (hb : 0 < β) (hg : 0 < γ) (hk : k ≤ n) : affordable p K d γ b β t k :=
  h.trans (mul_le_mul_of_nonneg_left (floor_anti p K d b hg (by positivity) hk) (by positivity))

end Layout

end Embed

end Exciton
