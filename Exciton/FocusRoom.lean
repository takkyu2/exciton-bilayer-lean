module

public import Exciton.FocusScale

/-! The same complex disk and the same additive error in every box with a prescribed contact degree. -/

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
variable {J : Finset ι} {g' : Net Z R}


def focusRadius (d : ℕ) (γ b : ℝ) :=
  min (1/2) (min (1 / (2*(1+(2*d:ℕ)*(2*b/γ)))) (γ / (4*(1+rateOne d γ b))))

theorem focus_room (d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) :
    let u := focusRadius d γ b
    0 < u ∧ u+u ≤ 1 ∧ (u+u)*(↑(2*d:ℕ)*(2*b/γ)) ≤ 1 ∧
      (u+u)*rateOne d γ b ≤ γ/2 := by
  have hh : 0 ≤ rateOne d γ b := by unfold rateOne capOne; positivity
  let u := focusRadius d γ b
  have hp : 0 < u := by unfold u focusRadius; positivity
  have h₁ : u ≤ 1/2 := min_le_left ..
  have h₂ : u ≤ 1 / (2*(1+(2*d:ℕ)*(2*b/γ))) := (min_le_right ..).trans (min_le_left ..)
  have h₃ : u ≤ γ / (4*(1+rateOne d γ b)) := (min_le_right ..).trans (min_le_right ..)
  rw [le_div_iff₀ (by positivity)] at h₂ h₃
  exact ⟨hp,by linarith only [h₁],by dsimp only [u] at *; linarith only [hp,h₂],
    by dsimp only [u] at *; linarith only [hp,h₃]⟩

def focusShift (d : ℕ) (γ b : ℝ) :=
  (↑(2*d:ℕ)*(b^2/γ)) + rateThree d γ b

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem guard_limit (hβ : 0 ≤ β) (hg : D.uniform γ) (hb : 0 ≤ b)
    (hv : ∀ i, ‖V i‖ ≤ b) (hj : J.card ≤ 2*d) (s : Finset T) :
    let r := focusRadius d γ b
    symmPart (D.gain G V (β*t^2) J) + (r+r) • D.pressureGuard s d β t γ b ≤
      (β*(γ/2)) • D.faultsAt s + (β*t^2*focusShift d γ b) • (1:Mat (Fock Z)) := by
  intro r
  obtain ⟨hr,hr',_,hr''⟩ := focus_room d hg.1 hb
  have he := Growth.norm (D.gain_norm G hg hv hj (mul_nonneg hβ (sq_nonneg t)))
  change symmPart _ ≤ _ at he
  have hh : 0 ≤ rateThree d γ b := by
    have := hg.1
    unfold rateThree capThree turnCap
    positivity
  rw [pressureGuard,smul_add,smul_smul,smul_smul,add_left_comm]
  refine add_le_add (smul_le_smul_of_nonneg_right ?_ (D.faultsAt_ge s)) ?_
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hr'' hβ
  apply le_trans (add_le_add he le_rfl)
  rw [← add_smul]
  apply smul_le_smul_of_nonneg_right _ (by exact zero_le_one)
  rw [focusShift,mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hr')

end Layout

end Embed

end Exciton
