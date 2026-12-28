module

public import Exciton.OffScale

/-! One endpoint of each weak link suffices to control the full microscopic perturbation. -/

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

def faults := ∑ a, (1 - D.P a)

def bare (V : ι → Mat (Fock Z)) (t : ℝ) :=
  D.total + t • ∑ i, V i

def thermal (V : ι → Mat (Fock Z)) (β t : ℝ) := (-β) • D.bare V t

def Small (γ b C t : ℝ) (d : ℕ) :=
  0 < C ∧ 6*(d*b) ≤ (γ/2)*C ∧ C*|t| ≤ 1

def toll (γ C t : ℝ) := γ/2*C^2*t^2

omit [Fintype T] [Fintype ι] in
theorem hop_free (h : Routed D.label G g α) (hi : a ∈ G.ends i) (θ : R → ℝ) :
    D.P a * bundle α g θ i * D.P a = 0 := by
  have hp := (D.base a).well.projection_commutes (D.constant a a).symm
  exact (h.opposite (D.base a).signs hi θ).sandwich (D.base a).fix
    (hp.eq.trans (D.base a).fix)

omit [Fintype T] [DecidableEq ι] in
theorem site_guard (hd : G.Degree d) (hb : 0 ≤ b) (hv : ∀ i, ‖V i‖ ≤ b)
    (hz : ∀ i, a ∈ G.ends i → D.P a * V i * D.P a = 0) (h : Small γ b C t d)
    (s : Finset ι) (hs : s ⊆ G.starAt a) :
    Guard (t • ∑ i ∈ s, V i) ((γ/2) • (1-D.P a) + toll γ C t • (1:Mat (Fock Z))) := by
  have hn : ‖∑ i ∈ s, V i‖ ≤ d*b := by
    refine (norm_sum_le ..).trans ((sum_le_sum fun i _ => hv i).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hs).trans (hd a))) hb
  have he : D.P a * (∑ i ∈ s, V i) * D.P a = 0 := by
    rw [Matrix.mul_sum,Matrix.sum_mul]
    exact sum_eq_zero fun i hi => hz i (G.in_star.mp (hs hi))
  exact screen_bound (D.base a).well.cut he hn h.1
    (by linarith [h.2.1,(norm_nonneg _).trans hn] : 3*(d*b) ≤ (γ/2)*C) h.2.2

end Layout

end Embed

end Exciton
