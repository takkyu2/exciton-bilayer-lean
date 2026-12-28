module

public import Exciton.TwistMean
public import Exciton.ExchangeGauge

/-! Quadratic upper cost for any counterflow twist on the weak edges. -/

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

variable {l l' : R → ℝ}
open SoftTwist

omit [Fintype T] [Fintype Z] [Fintype R] [DecidableEq T] [DecidableEq Z] in
theorem twist_dial (g : Net Z R) (t : ℝ) (θ : R → ℝ) :
    twistWeights (D.assemble g t) (D.twist θ) =
      D.assemble (dial g (fun e => Real.cos (θ e))) t := by
  suffices h : (twistWeights (D.assemble g t) (D.twist θ)).amp =
      (D.assemble (dial g (fun e => Real.cos (θ e))) t).amp by
    unfold twistWeights dial assemble at h ⊢
    congr 1
  funext e
  cases e with
  | inl i =>
    change Real.cos 0 * D.dense.amp i = _
    rw [Real.cos_zero,one_mul]
    rfl
  | inr i => exact mul_left_comm ..

theorem cosine_step (x : ℝ) : |1 - Real.cos x| ≤ x^2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
  have hh := Real.cos_two_mul (x/2)
  rw [show 2*(x/2) = x by ring] at hh
  have hx := pow_le_pow_left₀ (abs_nonneg _) (show |Real.sin (x/2)| ≤ |x/2| from Real.abs_sin_le_abs) 2
  rw [sq_abs,sq_abs] at hx
  nlinarith [Real.sin_sq_add_cos_sq (x/2),sq_nonneg x]

theorem second_quad (x y : ℝ) :
    deriv (deriv (fun s : ℝ => x + y * s^2)) 0 = 2*y := by
  have he : deriv (fun s : ℝ => x + y * s^2) = fun s => y * (2*s) := by
    funext s
    simp
  rw [he,((hasDerivAt_id' (0:ℝ)).const_mul 2 |>.const_mul y).deriv]
  ring

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem real_ratio [Nonempty T] (θ : R → ℝ) :
    let z := ceiling p K d γ b * (1+β*t^2) * (∑ r, θ r ^ 2)
    Exciton.Z (D.assemble g t) m U β 0 0 ≤
      Real.exp z * Exciton.Z (D.assemble g t) m U β (D.twist θ) (-D.twist θ) := by
  intro z
  have h := q.cost_left (fun e => Real.cos (θ e))
  rw [← D.twist_dial] at h
  have he := weaker (D.proper q.route.proper t) m U β (D.twist θ)
  have hb := q.temp
  have hC := ceiling_pos p K d γ b
  exact h.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun r _ => cosine_step (θ r))) (by positivity))) he
    (Z_pos _ (D.margin_fits q.inside) ..).le (Real.exp_pos _).le)

theorem curvature_upper [Nonempty T] (θ : R → ℝ) :
    curvature (D.assemble g t) m U β (D.twist θ) (-D.twist θ) ≤
      2 * (ceiling p K d γ b * (1+β*t^2) * (∑ r, θ r ^ 2) / β) := by
  let C := ceiling p K d γ b * (1+β*t^2) * (∑ r, θ r ^ 2)
  have hm := D.margin_fits q.inside
  rw [← second_quad (free (D.assemble g t) m U β 0 0) (C/β)]
  apply second_le (free_smooth _ hm ..) (by fun_prop) (by simp)
  intro s
  have h := q.real_ratio (s • θ)
  have he : D.twist (s • θ) = s • D.twist θ := by
    ext i
    cases i <;> simp [twist]
  have hs : ∑ r, (s • θ) r ^ 2 = (∑ r, θ r ^ 2) * s^2 := by
    rw [Finset.sum_mul]
    simp [Pi.smul_apply,mul_pow,mul_comm]
  dsimp only at h
  rw [he,hs,← mul_assoc] at h
  have hx := Real.log_le_log (Z_pos _ hm ..) h
  rw [Real.log_mul (Real.exp_pos _).ne' (Z_pos _ hm ..).ne',Real.log_exp] at hx
  rw [smul_neg,free,free,div_mul_eq_mul_div,← add_div]
  apply div_le_div_of_nonneg_right _ q.temp.le
  unfold C
  linarith only [hx]

end Budget
end Layout

end Embed

end Exciton
