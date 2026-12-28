module

public import Exciton.EchoQuadratic
public import Exciton.LocalShift

/-! Global rotations in the original two-number Fock space and in each spin-pair register. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Helix
open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate Kronecker
open Coupled

variable {X : Type}

def roll (c : X → ℕ) (z : ℂ) : Mat X →ₗ[ℂ] Mat X where
  toFun M := of fun i j => Coupled.phase z ((c j:ℤ)-c i) * M i j
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

theorem roll_apply (c : X → ℕ) (z : ℂ) (M : Mat X) (i j : X) :
    roll c z M i j = Coupled.phase z ((c j:ℤ)-c i) * M i j := rfl

theorem composition (z : ℂ) (k l : ℤ) : Coupled.phase z k * Coupled.phase z l = Coupled.phase z (k+l) := by
  rw [Coupled.phase,Coupled.phase,Coupled.phase,← Complex.exp_add,Int.cast_add,add_mul,add_mul]

theorem pivot (z w : ℂ) (k : ℤ) : Coupled.phase (z+w) k = Coupled.phase z k * Coupled.phase w k := by
  rw [Coupled.phase,Coupled.phase,Coupled.phase,← Complex.exp_add,mul_add,add_mul]

theorem product [Fintype X] (c : X → ℕ) (z : ℂ) (A B : Mat X) :
    roll c z (A*B) = roll c z A * roll c z B := by
  ext i j
  simp only [roll_apply,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm,composition]
  simp

theorem fixed {c : X → ℕ} {M : Mat X} (he : ∀ i j, M i j ≠ 0 → c i = c j)
    (z : ℂ) : roll c z M = M := by
  ext i j
  by_cases h : M i j = 0
  · simp [roll_apply,h]
  simp [roll_apply,he i j h,Coupled.phase]

theorem identity [DecidableEq X] (c : X → ℕ) (z : ℂ) :
    roll c z 1 = 1 := by
  refine fixed (fun i j h => ?_) z
  by_cases e : i=j
  · rw [e]
  simp [e] at h

theorem preserves_trace [Fintype X] (c : X → ℕ) (z : ℂ) (M : Mat X) :
    (roll c z M).trace = M.trace := by
  simp [Matrix.trace,roll_apply,Coupled.phase]

theorem pure {c : X → ℕ} {M : Mat X} (z : ℂ) {n : ℤ}
    (he : ∀ i j, M i j ≠ 0 → n = (c i:ℤ)-c j) :
    roll c z M = Coupled.phase z (-n) • M := by
  ext i j
  by_cases h : M i j = 0
  · simp [roll_apply,h]
  simp [roll_apply,he i j h]

theorem rotor_roll (n : ℕ) (κ : ℝ) (θ z : ℂ) :
    roll level z (rotor n κ θ) = rotor n κ (θ+z) := by
  simp only [Coupled.rotor,map_sum,map_smul]
  exact sum_congr rfl fun k _ => by
    rw [pure (c:=level) z (wave_degree n κ k).range,smul_smul,pivot]

end Helix

end Exciton
