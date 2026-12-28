module

public import Exciton.PacketWalk

/-! Explicit volume-independent temperature and hopping thresholds for charge comparisons. -/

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

def strength (γ b : ℝ) (d : ℕ) := 12*(1+d*b)/γ

def weakRadius (p K : ℕ) (γ b : ℝ) (d : ℕ) :=
  1 / (strength γ b d * (1+4*((p:ℝ)*K)))

def winter (p K : ℕ) (γ : ℝ) := 16*(p:ℝ)*(K:ℝ)^2/γ

theorem weakRadius_pos (p K : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (d : ℕ) :
    0 < weakRadius p K γ b d := by unfold weakRadius strength; positivity

theorem count_window (hg : 0 < γ) (hb : 0 ≤ b)
    (ht : |t| ≤ weakRadius p K γ b d) (hw : winter p K γ ≤ β) :
    let C := strength γ b d
    Small γ b C t d ∧ 2*((p:ℝ)*K) * amount K β γ C t ≤ β*(γ/2) := by
  intro C
  have hc : 0 < C := by unfold C strength; positivity
  have he : 0 ≤ β := le_trans (by unfold winter; positivity) hw
  rw [weakRadius,le_div_iff₀ (by change 0 < C * _; positivity)] at ht
  have hh : C*|t| + 4*((p:ℝ)*K)*(C*|t|) ≤ 1 := by
    change |t| * (C * _) ≤ 1 at ht
    linarith
  have ha : 0 ≤ C*|t| := by positivity
  have hx : 0 ≤ 4*((p:ℝ)*K)*(C*|t|) := by positivity
  have hy : C*|t| ≤ 1 := by linarith
  constructor
  · refine ⟨hc,?_,hy⟩
    unfold C strength
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hb]
  have hs : 4*((p:ℝ)*K)*(C^2*t^2) ≤ 1 := by
    rw [← sq_abs t,← mul_pow,sq,← mul_assoc]
    exact (mul_le_of_le_one_right hx hy).trans (by linarith)
  rw [winter,div_le_iff₀ hg] at hw
  have ht' := mul_le_mul_of_nonneg_left hs (mul_nonneg he hg.le)
  unfold amount toll
  linarith only [hw,ht']

end Layout

end Embed

end Exciton
