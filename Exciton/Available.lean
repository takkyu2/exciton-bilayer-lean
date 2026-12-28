module

public import Exciton.LowGain

/-! A change at one active component lands in the neighboring canonical low space. -/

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

def ready (m k : ℕ) (a : T) :=
  univ.filter (fun j : D.Spin a => ∃ i : D.Spin a, m+i.val = k+j.val)

omit [Fintype Z] [DecidableEq Z] in
theorem put_number (u : D.Config) (a : T) (i : D.Spin a) :
    D.filling (D.put u a i) + (u a).val = D.filling u + i.val := by
  have hs : ∑ c ∈ univ.erase a, (D.put u a i c).val =
      ∑ c ∈ univ.erase a, (u c).val :=
    sum_congr rfl fun c hc => by simp [put,(mem_erase.mp hc).1]
  rw [filling,← sum_erase_add _ _ (mem_univ a),hs,filling,
    ← sum_erase_add _ (fun c => (u c).val) (mem_univ a)]
  simp [put,add_right_comm]

theorem reach_low (i j : D.Spin a) (he : m+i.val = k+j.val) :
    D.low k * (D.unit a i j * D.low m) = D.unit a i j * D.low m := by
  rw [show D.low m = ∑ u ∈ D.selected m, D.spinUnit u u from rfl,Matrix.mul_sum,Matrix.mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [D.change_one]
  split
  next hj =>
    rw [D.low_at,ite_eq_left]
    have hh := D.put_number u a i
    rw [← hj,(mem_filter.mp hu).2] at hh
    omega
  exact Matrix.mul_zero _

theorem select_low (a : T) (j : D.Spin a) (m : ℕ) :
    D.low m * (D.unit a j j) * D.low m =
      ∑ u ∈ D.selected m, if j = u a then D.spinUnit u u else 0 := by
  rw [Matrix.mul_assoc,show D.unit a j j * D.low m =
    ∑ u ∈ D.selected m, D.unit a j j * D.spinUnit u u from Matrix.mul_sum ..,Matrix.mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [D.change_one]
  by_cases he : j = u a
  · subst j
    have hz : D.put u a (u a) = u := Function.update_eq_self _ _
    rw [ite_eq_left rfl,ite_eq_left rfl,hz,D.low_at,ite_eq_left (mem_filter.mp hu).2]
  simp [he]

end Layout

end Embed

end Exciton
