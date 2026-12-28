module

public import Exciton.TrialBound

/-! Canonical control of local excitation density in the full interacting system. -/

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

def amount (K : ℕ) (β γ C t : ℝ) := 2*K + β*toll γ C t

theorem exponent_floor (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (h : Small γ b C t d) (he : 0 ≤ β) :
    (β*(γ/2)) • D.faults ≤ -D.thermal (bundle α g θ) β t +
      (Fintype.card T * (β*toll γ C t)) • (1:Mat (Fock Z)) := by
  have ht := smul_le_smul_of_nonneg_left (D.bare_cost hr θ hd hb hw hg h) he
  rw [smul_smul,smul_add,smul_smul,mul_left_comm β (Fintype.card T:ℝ)] at ht
  rwa [thermal,neg_smul,neg_neg]

theorem fault_density (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (h : Small γ b C t d) (he : 0 ≤ β) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hl : D.first ≤ m) (hu : m ≤ D.last) :
    (β*(γ/2)) * mean (D.thermal (bundle α g θ) β t) (sectionAt Z m m) D.faults ≤
      (Fintype.card T * amount K β γ C t) * D.packet α g θ m β t := by
  have ht := energy_mean (D.thermal_adj (bundle_adj α g θ) β t) (section_cut Z m m)
    (D.thermal_keep α g θ β t m) (D.packet_one hr θ hl hu β t)
    (D.state_count hK) (D.exponent_floor hr θ hd hb hw hg h he)
  rw [map_smul,smul_eq_mul,← mul_add] at ht
  exact ht

theorem packet_cap (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (h : Small γ b C t d) (he : 0 ≤ β) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (m : ℕ) :
    D.packet α g θ m β t ≤ Real.exp (Fintype.card T * amount K β γ C t) := by
  rw [amount,mul_add]
  refine trace_budget (D.thermal_adj (bundle_adj α g θ) β t) (section_cut Z m m) (D.state_count hK) ?_
  have ht := D.exponent_floor hr θ hd hb hw hg h he
  rw [neg_add_eq_sub] at ht
  exact sub_nonneg.mp ((smul_nonneg (mul_nonneg he (half_pos hg.1).le) D.faults_ge).trans ht)

end Layout

end Embed

end Exciton
