module

public import Exciton.ReadyCounts
public import Exciton.LocalMove

/-! Sum all transitions whose initial label admits a unit charge change. -/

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

def options (m k : ℕ) (M : Mat (Fock Z)) :=
  ∑ a, ∑ j ∈ D.ready m k a, massOf (D.low m * D.unit a j j * D.low m) M

theorem options_eq (M : Mat (Fock Z)) (m k : ℕ) :
    D.options m k M = ∑ u ∈ D.selected m, (D.chances m k u:ℝ) * massOf (D.spinUnit u u) M := by
  simp only [options,D.site_mass]
  rw [sum_comm]
  simp only [chances,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_mul,
    ite_mul,one_mul,zero_mul]

theorem options_ge (ha : M.IsHermitian)
    (hl : ∀ u ∈ D.selected m, Fintype.card T ≤ L * D.chances m k u) :
    (Fintype.card T:ℝ) * massOf (D.low m) M ≤ L * D.options m k M := by
  have hq : massOf (D.low m) M = ∑ u ∈ D.selected m, massOf (D.spinUnit u u) M := by
    rw [massOf,low,Matrix.mul_sum,trace_sum,Complex.re_sum]; rfl
  rw [D.options_eq,hq,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl u hu) (D.spin_mass ha u)

theorem options_le (h : Routed D.label G g α) (hg : D.uniform γ) (hd : G.Degree d)
    (hw : Bound α g b) (θ : R → ℝ) (x y : ℝ) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (m k : ℕ) :
    let M := D.gain G (bundle α g θ) x univ
    (1+y) * D.options m k M ≤
      Fintype.card T * ((K+1:ℝ) * (Real.exp y * massOf (D.low k) M +
        loadAt x b γ d * massOf (D.low m) M)) := by
  intro M
  have ha := D.gain_adj G (bundle_adj α g θ) x univ
  have hc : 0 ≤ loadAt x b γ d := by have := hg.1; unfold loadAt; positivity
  have hp : 0 ≤ Real.exp y * massOf (D.low k) M + loadAt x b γ d * massOf (D.low m) M :=
    add_nonneg (mul_nonneg (Real.exp_pos y).le (mass_ge (D.low_cut k) ha))
      (mul_nonneg hc (mass_ge (D.low_cut m) ha))
  rw [options,Finset.mul_sum,← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine (sum_le_sum fun j hj => D.attempt h hg hd hw θ x y hj).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast D.ready_card (hK a) m k) hp

end Layout

end Embed

end Exciton
