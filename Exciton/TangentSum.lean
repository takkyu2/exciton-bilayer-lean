module

public import Exciton.ReadyOperator
public import Exciton.HopTangent

/-! Sitewise transfer bound including all microscopic particle sectors on the other sites. -/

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

def bill (a : T) (β γ C t : ℝ) :=
  (β*(γ/2)) • (1-D.P a) + (β*toll γ C t) • (1:Mat (Fock Z))

omit [Fintype T] [DecidableEq T] in
theorem bill_ge (a : T) (he : 0 ≤ β) (hg : 0 < γ) (C t : ℝ) : 0 ≤ D.bill a β γ C t := by
  unfold bill toll
  exact add_nonneg (smul_nonneg (by positivity) (D.base a).well.cut.flip.ge)
    (smul_nonneg (by positivity) zero_le_one)

theorem one_transfer (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (h : Small γ b C t d) (he : 0 ≤ β) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (y : ℝ) (m k : ℕ) (a : T) :
    let A := D.thermal (bundle α g θ) β t
    (1+y)*mean A (sectionAt Z m m) (D.movable m k a) ≤
      (K+1:ℝ)*(Real.exp y*D.packet α g θ k β t + mean A (sectionAt Z m m) (D.bill a β γ C t)) := by
  intro A
  have ha := D.thermal_adj (bundle_adj α g θ) β t
  have hp := section_cut Z m m
  have hh (j : D.Spin a) (hj : j ∈ D.ready m k a) :
      (1+y)*mean A (sectionAt Z m m) (D.unit a j j) ≤
        Real.exp y*D.packet α g θ k β t + mean A (sectionAt Z m m) (D.bill a β γ C t) := by
    obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
    have hx := shift_guard ha hp (section_cut Z k k) (D.thermal_keep α g θ β t m)
      (D.one_norm a i j) (D.reach_full i j hi)
      (D.tangent_guard hr θ hd hb hw h he a i j) y
    rw [D.unit_star,D.unit_times,ite_eq_left rfl] at hx
    exact hx
  rw [movable,map_sum,Finset.mul_sum]
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast D.ready_card (hK a) m k)
    (add_nonneg (mul_nonneg (Real.exp_pos _).le (mass_ge (section_cut ..) ha))
      (mean_ge ha hp (D.bill_ge a he hg.1 C t)))

end Layout

end Embed

end Exciton
