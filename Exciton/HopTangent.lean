module

public import Exciton.HopChange

/-! Quadratic error for a particle transfer in the original bilayer, before any low-sector restriction. -/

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

theorem tangent_guard (hr : Routed D.label G g α) (θ : R → ℝ) (hd : G.Degree d)
    (hb : 0 ≤ b) (hw : Bound α g b) (h : Small γ b C t d) (he : 0 ≤ β)
    (a : T) (i j : D.Spin a) :
    let A := D.thermal (bundle α g θ) β t
    let J := D.unit a i j
    Guard (Jᴴ * (A*J-J*A)) ((β*(γ/2)) • (1-D.P a) + (β*toll γ C t) • (1:Mat (Fock Z))) := by
  intro A J
  let B := ∑ e ∈ G.starAt a, bundle α g θ e
  have hz : D.P a * B * D.P a = 0 := by
    unfold B
    rw [Matrix.mul_sum,Matrix.sum_mul]
    exact sum_eq_zero fun e he => D.hop_free hr (G.in_star.mp he) θ
  have hn : ‖B‖ ≤ d*b := by
    refine (norm_sum_le ..).trans ((sum_le_sum fun e _ => bundle_norm hw θ e).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd a)) hb
  have hm : ‖Jᴴ * (B*J-J*B)‖ ≤ 2*(d*b) := by
    have hj : ‖J‖ ≤ 1 := D.one_norm a i j
    have hj' : ‖Jᴴ‖ ≤ 1 := by rwa [← star_eq_conjTranspose,norm_star]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hj').trans
      ((norm_bracket B J).trans ((mul_le_of_le_one_right (by positivity) hj).trans
        (mul_le_mul_of_nonneg_left hn (by norm_num)))))
  have hf : D.P a * (Jᴴ * (B*J-J*B)) * D.P a = 0 := by
    have hl : Jᴴ * D.P a = Jᴴ := by rw [show J = D.unit a i j from rfl,D.unit_star,D.unit_out]
    have he' : D.P a * J = J := D.unit_in _ _ _
    have h₁ : D.P a * (B*J-J*B) * D.P a = 0 := by
      have h₂ : D.P a * B * J = 0 := by
        rw [← he',← Matrix.mul_assoc,hz,Matrix.zero_mul]
      have h₃ : J * B * D.P a = 0 := by
        have ht : J * D.P a = J := D.unit_out _ _ _
        rw [← ht,Matrix.mul_assoc J,Matrix.mul_assoc J]
        rw [hz,Matrix.mul_zero]
      rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,h₂,Matrix.zero_mul,
        ← Matrix.mul_assoc,he',h₃,sub_zero]
    calc
      _ = (D.P a * Jᴴ) * (D.P a * (B*J-J*B) * D.P a) := by
        simp only [Matrix.mul_assoc,← Matrix.mul_assoc Jᴴ (D.P a),hl]
      _ = _ := by rw [h₁,Matrix.mul_zero]
  have ht := (screen_bound (D.base a).well.cut hf hm h.1
    (by linarith [h.2.1] : 3*(2*(d*b)) ≤ (γ/2)*C) h.2.2).scale (-β)
  unfold A thermal
  rw [Matrix.smul_mul,Matrix.mul_smul,← smul_sub,D.local_motion hr θ a i j,
    Matrix.mul_smul,Matrix.mul_smul]
  rw [abs_neg,abs_of_nonneg he,smul_add,smul_smul β,smul_smul β] at ht
  exact ht

end Layout

end Embed

end Exciton
