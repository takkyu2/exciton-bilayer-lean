module

public import Exciton.Available
public import Exciton.IncidentNorm

/-! A charge transfer estimate for a specified initial band label. -/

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

theorem attempt (h : Routed D.label G g α) (hg : D.uniform γ) (hd : G.Degree d)
    (hw : Bound α g b) (θ : R → ℝ) (x y : ℝ) {j : D.Spin a} (hj : j ∈ D.ready m k a) :
    let M := D.gain G (bundle α g θ) x univ
    (1+y) * massOf (D.low m * D.unit a j j * D.low m) M ≤
      Real.exp y * massOf (D.low k) M + loadAt x b γ d * massOf (D.low m) M := by
  obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
  have ht := shift_mass (D.gain_adj G (bundle_adj α g θ) x univ)
    (D.low_cut m) (D.low_cut k) (D.low_gain h θ m x) (D.one_norm a i j)
    (D.reach_low i j hi)
    (D.comm_gain h hg hd hw θ x a (atom (D.piece a).positive i j) (D.one_norm a i j)) y
  rw [D.unit_star,D.unit_times,ite_eq_left rfl] at ht
  exact ht

theorem site_mass (M : Mat (Fock Z)) (a : T) (m k : ℕ) :
    ∑ j ∈ D.ready m k a, massOf (D.low m * D.unit a j j * D.low m) M =
      ∑ u ∈ D.selected m, if u a ∈ D.ready m k a then massOf (D.spinUnit u u) M else 0 := by
  simp only [D.select_low,massOf,Matrix.mul_sum,trace_sum,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp [mul_ite,apply_ite Matrix.trace,apply_ite Complex.re]

end Layout

end Embed

end Exciton
