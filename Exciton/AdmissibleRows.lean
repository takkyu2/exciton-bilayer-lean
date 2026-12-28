module

public import Exciton.TimeChoice

/-! Uniform space-time bounds for every sufficiently large inverse temperature. -/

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

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}
variable {z' : Fin n → T → ℂ} {V' : Fin n → ι → Mat (Fock Z)}
    {q : Fin n → Finset T}

theorem choose_span (p K d L : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    ∃ ε W : ℝ, 0 < ε ∧ 0 < W ∧ ∀ t β : ℝ, |t| ≤ ε → W ≤ β →
      ∃ n : ℕ, ∃ τ : ℝ, β = n*τ ∧ SpanOK p K d L n γ b b' t τ := by
  let T₀ := 2*radius L/γ
  let v := 2*T₀*(γ/2)
  let B := Real.exp (2*(v*2))*b'
  let C := strength γ B d
  let r := ratePart p K d γ b C
  let H := overhead p K d γ b
  let x := Expansion.cost L
  have hx : 0 < x := cost_pos L
  have hr : 0 ≤ r := ratePart_ge p K d hg _ _
  have hR : 0 < radius L := zero_lt_one.trans (radius_gt _)
  have hT : 0 < T₀ := by unfold T₀; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  let ε := min (min (weakRadius p K γ b d) (weakRadius p K γ B d))
    (Real.sqrt ((x/2)/(2*T₀*r+1)))
  let W := max (max (2*T₀) (winter p K γ)) (H/(x/2) * (2*T₀))
  refine ⟨ε,W,lt_min (lt_min (weakRadius_pos p K hg hb d) (weakRadius_pos p K hg hB d))
    (by positivity),lt_max_of_lt_left (lt_max_of_lt_left (by positivity)),?_⟩
  intro t β ht hβ
  have hβ' := le_of_max_le_left hβ
  have hβ'' := le_of_max_le_right hβ
  obtain ⟨n,τ,hk,ht₁,ht₂,he⟩ := split_time hT (le_of_max_le_left hβ')
  subst β
  have hn : 0 ≤ (n:ℝ) := by positivity
  have ha := le_of_le_min_left ht
  have hc := le_of_max_le_right hβ'
  have he := hT.trans_le ht₁
  refine ⟨n,τ,rfl,he,hk,le_of_le_min_left ha,hc,?_,v,C,
    mul_le_mul_of_nonneg_right ht₂ (by positivity),
    (count_window hg hB (le_of_le_min_right ha) hc).1,?_⟩
  · refine le_trans ?_ (Real.add_one_le_exp _)
    have hh : T₀*(γ/2) = radius L := by unfold T₀; field_simp
    exact (hh.symm.le.trans (mul_le_mul_of_nonneg_right ht₁ (by positivity))).trans
      (le_add_of_nonneg_right zero_le_one)
  refine (factor_cap ..).trans (Real.exp_le_exp.mpr ?_)
  have hl : H ≤ n*(x/2) := (div_le_iff₀ (half_pos hx)).mp (le_of_mul_le_mul_right
    (hβ''.trans (mul_le_mul_of_nonneg_left ht₂ hn)) (by positivity))
  have hs := pow_le_pow_left₀ (abs_nonneg t) (le_of_le_min_right ht) 2
  rw [Real.sq_sqrt (by positivity)] at hs
  rw [sq_abs,le_div_iff₀ (by positivity)] at hs
  have hu : τ*r*t^2 ≤ x/2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ht₂ hr).trans
      (le_add_of_nonneg_right zero_le_one)) (sq_nonneg t)).trans hs
  calc
    _ = H + n * (τ*r*t^2) := by change H + n*τ*r*t^2 = _; ring
    _ ≤ n*(x/2) + n*(x/2) := add_le_add hl (mul_le_mul_of_nonneg_left hu hn)
    _ = _ := by change _ = (n:ℝ)*x; ring

end Layout

end Embed

end Exciton
