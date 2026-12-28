module

public import Exciton.BackdropGain

/-! A single positive threshold works for every possible exchange background. -/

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


def extraFactor (p K d : ℕ) (γ b x ε : ℝ) :=
  ε / cubeCost p K d γ b x ^ (2*d)

def mixingRadius (p K d : ℕ) (γ b x ε : ℝ) :=
  spreadRadius p K d γ b x (extraFactor p K d γ b x ε)

theorem extraFactor_pos (p K d : ℕ) (γ b x : ℝ) {ε : ℝ} (he : 0 < ε) :
    0 < extraFactor p K d γ b x ε := div_pos he (pow_pos (cubeCost_pos ..) _)

theorem mixingRadius_pos (p K d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    0 < mixingRadius p K d γ b x ε :=
  spreadRadius_pos p K d hg hb x (extraFactor_pos _ _ _ _ _ _ he)

theorem margin_cost (p K d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (hy : y ≤ x)
    {ε : ℝ} (he : 0 < ε) (h : n ≤ k * (2*d)^2) (hu : 0 ≤ u) :
    let A := extraFactor p K d γ b x ε
    2^n * (Real.exp (4*↑n) * (cubeCost p K d γ b y ^ marginCount d n * 9 * u) *
      (2 / (2 / roll p K d γ b x A ^ ((2*d)^2)))^k) ≤ ε^n * 9 * u := by
  intro A
  have ha : 0 < A := extraFactor_pos _ _ _ _ _ _ he
  have hm := cubeCost_pos p K d γ b y
  have hn := cubeCost_pos p K d γ b x
  have hc := reduced_cost p K d hg hb hy ha h
    (mul_nonneg (pow_nonneg hm.le (2*d*n)) hu)
  rw [marginCount,add_mul,one_mul,pow_add]
  refine le_trans (le_of_eq ?_) (hc.trans ?_)
  · ring
  have hd : A * cubeCost p K d γ b y ^ (2*d) ≤ ε := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (cube_mono p K d hg hb hy) _) ha.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd n) (by norm_num)) hu)
  rw [mul_pow,← pow_mul]
  ring

end Layout

end Embed

end Exciton
