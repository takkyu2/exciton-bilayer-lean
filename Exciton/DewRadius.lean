module

public import Exciton.DewTrace

/-! A hopping threshold for an arbitrary prescribed contact weight. -/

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

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

open Expansion
variable {ρ : ℝ} {Y : Finset ι}


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
variable {z : ι → ℂ} {R₀ : ℝ}

def dew (d : ℕ) (γ b C x ε : ℝ) :=
  min 1 (ε / (2 * Real.exp (2 + x*localLoss d γ b C)))

def dewRadius (d : ℕ) (γ b C x ε : ℝ) :=
  focusRadius d γ b / (2 / dew d γ b C x ε ^ ((2*d)^2))

theorem dew_pos (d : ℕ) (γ b C x : ℝ) (he : 0 < ε) : 0 < dew d γ b C x ε := by
  unfold dew
  positivity

theorem dewRadius_pos (d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (C x : ℝ) (he : 0 < ε) :
    0 < dewRadius d γ b C x ε :=
  div_pos (focus_room d hg hb).1 (div_pos (by norm_num) (pow_pos (dew_pos _ _ _ _ _ he) _))

theorem dew_bill (d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (C : ℝ)
    (he : 0 < ε) (hy : y ≤ x) (h : n ≤ k * (2*d)^2) (hu : 0 ≤ u) (R₀ : ℝ) :
    2^n * (u * Real.exp (2*↑n + ↑n*(y*localLoss d γ b C) + R₀) *
      (2 / (2 / dew d γ b C x ε ^ ((2*d)^2)))^k) ≤ ε^n * (u * Real.exp R₀) := by
  have ht := dew_pos d γ b C x he
  have h₁ : (2 * Real.exp (2 + y*localLoss d γ b C)) * dew d γ b C x ε ≤ ε :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hy (localLoss_nn d hg hb C)))) (by norm_num)) ht.le).trans
      ((le_div_iff₀' (by positivity)).mp (min_le_right _ _))
  have h₂ := pow_le_pow_of_le_one ht.le (show dew d γ b C x ε ≤ 1 from min_le_left ..) h
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← pow_mul,Nat.mul_comm _ k,mul_comm 2 (n:ℝ),← mul_add,Real.exp_add,Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity))
    (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ n)
    (by positivity : 0 ≤ u * Real.exp R₀))
  simp only [mul_pow]
  exact le_of_eq (by ring)

end Layout

end Embed

end Exciton
