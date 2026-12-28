module

public import Exciton.BareMix

/-! Summing the microscopic quadratic bounds without counting any hopping term twice. -/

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

omit [DecidableEq T] in
theorem faults_ge : 0 ≤ D.faults := sum_nonneg fun a _ => (D.base a).well.cut.flip.ge

omit [DecidableEq T] in
theorem faults_gap (hg : D.uniform γ) : γ • D.faults ≤ D.total := by
  rw [faults,Finset.smul_sum,total]
  exact sum_le_sum fun a _ => ((D.piece a).lower hg.1 (hg.2 a)).gap

omit [DecidableEq T] [DecidableEq ι] in
theorem bare_adj (hv : ∀ i, (V i).IsHermitian) (t : ℝ) : (D.bare V t).IsHermitian := by
  apply IsHermitian.add D.total_adj
  apply IsHermitian.smul _ (by simp [IsSelfAdjoint])
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun i _ => (hv i).eq

omit [DecidableEq T] [DecidableEq ι] in
theorem thermal_adj (hv : ∀ i, (V i).IsHermitian) (β t : ℝ) :
    (D.thermal V β t).IsHermitian :=
  (D.bare_adj hv t).smul (by simp [IsSelfAdjoint])

omit [DecidableEq ι] in
theorem hop_guard (hd : G.Degree d) (hb : 0 ≤ b) (hv : ∀ i, ‖V i‖ ≤ b)
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0) (h : Small γ b C t d) :
    Guard (t • ∑ i, V i) ((γ/2) • D.faults +
      (Fintype.card T * toll γ C t) • (1:Mat (Fock Z))) := by
  have hh (a : T) : (univ.filter fun i => G.l i = a) ⊆ G.starAt a := by
    intro i hi
    rw [← (mem_filter.mp hi).2,G.in_star]
    simp [Links.ends]
  have ht := Guard.sum univ (fun a _ => D.site_guard hd hb hv (hz a) h _ (hh a))
  rw [← Finset.smul_sum,sum_fiberwise,sum_add_distrib,← Finset.smul_sum,sum_const,
    card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul] at ht
  exact ht

theorem bare_cost (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (h : Small γ b C t d) : (γ/2) • D.faults ≤ D.bare (bundle α g θ) t +
      (Fintype.card T * toll γ C t) • (1:Mat (Fock Z)) := by
  have ht := (D.hop_guard hd hb (bundle_norm hw θ) (fun _ _ hi => D.hop_free hr hi θ) h).lower
  have ha : (t • ∑ i, bundle α g θ i).IsHermitian := by
    apply IsHermitian.smul _ (by simp [IsSelfAdjoint])
    rw [IsHermitian,conjTranspose_sum]
    exact sum_congr rfl fun i _ => (bundle_adj α g θ i).eq
  rw [symm_self ha] at ht
  exact le_trans (le_of_eq (show _ = (γ • D.faults + -((γ/2) • D.faults +
    (Fintype.card T * toll γ C t) • (1:Mat (Fock Z)))) +
      (Fintype.card T * toll γ C t) • (1:Mat (Fock Z)) from by module))
    (add_le_add (add_le_add (D.faults_gap hg) ht) le_rfl)

end Layout

end Embed

end Exciton
