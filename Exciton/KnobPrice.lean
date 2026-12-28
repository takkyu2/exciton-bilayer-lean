module

public import Exciton.KnobSlope

/-! Lipschitz comparison of canonical log partitions at the exchange scale. -/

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

theorem spot_exact (p K d : ℕ) (β γ b t : ℝ) :
    spotCost p K d β γ b t = spotCost p K d 0 γ b 1 +
      (spotCost p K d 1 γ b 1 - spotCost p K d 0 γ b 1) * (β*t^2) := by
  simp only [spotCost,factor,Real.log_mul (show (9:ℝ) ≠ 0 by norm_num) (show (4:ℝ)^K * Real.exp _ ≠ 0 from mul_ne_zero (by positivity) (Real.exp_pos _).ne'),
    Real.log_mul (show (4:ℝ)^K ≠ 0 by positivity) (Real.exp_pos _).ne',
    Real.log_exp,tollPer,fare,moveCost,amount,toll]
  ring

def ceiling (p K d : ℕ) (γ b : ℝ) :=
  1 + |spotCost p K d 0 γ (3*b) 1| +
    |spotCost p K d 1 γ (3*b) 1 - spotCost p K d 0 γ (3*b) 1|

theorem ceiling_pos (p K d : ℕ) (γ b : ℝ) : 0 < ceiling p K d γ b := by
  unfold ceiling
  positivity

theorem spot_le (p K d : ℕ) (γ b : ℝ) (hβ : 0 ≤ β) (t : ℝ) :
    spotCost p K d β γ (3*b) t ≤ ceiling p K d γ b * (1+β*t^2) := by
  rw [spot_exact, mul_add, mul_one]
  unfold ceiling
  refine add_le_add ((le_abs_self _).trans ?_) (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans ?_) (mul_nonneg hβ (sq_nonneg _)))
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left one_pos.le) (abs_nonneg _)
  exact le_add_of_nonneg_left (by positivity)

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem cost [Nonempty T] (hl : ∀ e, |l e| ≤ 2) (l' : R → ℝ) :
    Exciton.Z (D.assemble (dial g l) t) m U β 0 0 ≤
      Real.exp (ceiling p K d γ b * (1+β*t^2) * ∑ r, |l r - l' r|) *
        Exciton.Z (D.assemble (dial g l') t) m U β 0 0 := by
  have hh := q.log_bound hl l'
  have hz : D.twist (0 : R → ℝ) = 0 := by funext i; cases i <;> rfl
  obtain ⟨ha,hb⟩ := D.margin_in q.inside
  have h₀ : 0 ≤ D.packet α (dial g l') 0 m β t :=
    zero_le_one.trans (D.packet_one (dial_route q.route l') 0 ha hb β t)
  have hd := hh.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (spot_le p K d γ b q.temp.le t)
      (sum_nonneg (fun _ _ => abs_nonneg _)))) h₀)
  rw [D.packet_eq (dial_route q.route l).proper,D.packet_eq (dial_route q.route l').proper,
    hz,neg_zero,mul_left_comm (Real.exp (_ * ∑ r, |l r - l' r|))] at hd
  exact le_of_mul_le_mul_left hd (Real.exp_pos _)

theorem cost_right [Nonempty T] (hl : ∀ e, |l e| ≤ 2) :
    Exciton.Z (D.assemble (dial g l) t) m U β 0 0 ≤
      Real.exp (ceiling p K d γ b * (1+β*t^2) * ∑ r, |l r - 1|) *
        Exciton.Z (D.assemble g t) m U β 0 0 := by
  have h := q.cost hl (fun _ => 1)
  simpa [dial] using h

theorem cost_left [Nonempty T] (l : R → ℝ) :
    Exciton.Z (D.assemble g t) m U β 0 0 ≤
      Real.exp (ceiling p K d γ b * (1+β*t^2) * ∑ r, |1 - l r|) *
        Exciton.Z (D.assemble (dial g l) t) m U β 0 0 := by
  have h := q.cost (l:=fun _ => 1) (by intro; norm_num) l
  simpa [dial] using h

end Budget
end Layout

end Embed

end Exciton
