module

public import Exciton.CubeLimit

/-! A strictly positive microscopic scale for any specified penalty per contact. -/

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

open Expansion Cascade
variable {ρ : ℝ}


def roll (p K d : ℕ) (γ b x ε : ℝ) :=
  min 1 (ε / (2*Real.exp 4*cubeCost p K d γ b x))

def spreadRadius (p K d : ℕ) (γ b x ε : ℝ) :=
  focusRadius d γ b / (2 / roll p K d γ b x ε ^ ((2*d)^2))

theorem roll_pos (p K d : ℕ) (γ b x : ℝ) {ε : ℝ} (he : 0 < ε) :
    0 < roll p K d γ b x ε := by
  have := cubeCost_pos p K d γ b x
  unfold roll
  positivity

theorem spreadRadius_pos (p K d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    0 < spreadRadius p K d γ b x ε :=
  div_pos (focus_room d hg hb).1 (div_pos (by norm_num) (pow_pos (roll_pos _ _ _ _ _ _ he) _))

theorem cube_mono (p K d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (hy : y ≤ x) :
    cubeCost p K d γ b y ≤ cubeCost p K d γ b x := by
  refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hy (shift_ge d hg hb)))
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) (ceiling_pos ..).le)) _)
    (sq_nonneg _) (Real.exp_pos _).le

theorem reduced_cost (p K d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (hy : y ≤ x)
    {ε : ℝ} (he : 0 < ε) (h : n ≤ k * (2*d)^2) (hu : 0 ≤ u) :
    2^n * (Real.exp (4*↑n) * (cubeCost p K d γ b y ^ n * 9 * u) *
      (2 / (2 / roll p K d γ b x ε ^ ((2*d)^2)))^k) ≤ ε^n * 9 * u := by
  have ht := roll_pos p K d γ b x he
  have hm := cubeCost_pos p K d γ b y
  have hn := cubeCost_pos p K d γ b x
  have h₁ : (2*Real.exp 4*cubeCost p K d γ b y) * roll p K d γ b x ε ≤ ε :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cube_mono p K d hg hb hy) (by positivity)) ht.le).trans
      ((le_div_iff₀' (by positivity)).mp (min_le_right _ _))
  have h₂ := pow_le_pow_of_le_one ht.le (show roll p K d γ b x ε ≤ 1 from min_le_left ..) h
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← pow_mul,Nat.mul_comm _ k,mul_comm 4,Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity))
    (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ n) (by norm_num)) hu)
  simp only [mul_pow]
  exact le_of_eq (by ring)

end Layout

end Embed

end Exciton
