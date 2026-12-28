module

public import Exciton.ChangedHeat

/-! Endpoint cost for an entire imaginary-time layer with complex hopping multipliers. -/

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

theorem pulse_bound (hr : Routed D.label G g α) (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b)
    (hg : D.uniform γ) (he : 0 ≤ τ)
    (h : Small γ (inflation b r₀ (τ*(γ/2))) C t d)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (h₀ : 0 ≤ r₀) (hl : ∀ i, ‖l i‖ ≤ r₀) (hx : ∀ i ∉ incident G s, l i = 1) :
    ‖exp ((τ*(γ/2)) • D.faultsAt s) * exp ((-τ) • D.taxed (change l α g) t f)‖ ≤
      Real.exp (τ*(s.card * excess K ν γ C t - D.floorAt α g t f)) := by
  apply push_bound
  intro u hu
  let v := τ*(γ/2)
  have hv : 0 ≤ v := mul_nonneg he (half_pos hg.1).le
  have hu' : |u*v| ≤ v := by
    rw [abs_of_nonneg (mul_nonneg hu.1 hv)]
    exact mul_le_of_le_one_left hv hu.2
  change Growth (actBy (u • v • D.faultsAt s)
      ((-τ) • D.taxed (change l α g) t f) + v • D.faultsAt s) _
  rw [smul_smul,D.act_time]
  exact D.patch_growth hr hd (by unfold inflation; positivity) (D.varied_bound hr hw s hu' hl)
    (D.varied_zero hr s _ l) hg h hK hν hf (D.varied_omit hr hx _) he

end Layout

end Embed

end Exciton
