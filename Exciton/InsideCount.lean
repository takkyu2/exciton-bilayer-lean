module

public import Exciton.Tax
public import Exciton.FullBasis

/-! The electron count with a single island omitted is still an exact diagonal observable. -/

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

def electrons (Z : Type) (v : Fock Z) : ℝ := v.1.card

def inside (a : T) (v : Fock Z) : ℝ :=
  ∑ x, if (D.piece a).p x ∈ v.1 then (1:ℝ) else 0

def restCount (a : T) := electrons Z - D.inside a

omit [Fintype T] [DecidableEq T] in
theorem inside_matrix (a : T) : levels (D.inside a) = D.sizeAt a false := by
  rw [sizeAt,population_ship,species,ite_eq_right (by decide : ¬ false = true)]
  ext ⟨u,v⟩ ⟨i,j⟩
  by_cases hu : u = i <;> by_cases hv : v = j <;>
    simp [channel,levels,inside,Matrix.sum_apply,singleHop_diag,kroneckerMap_apply,
      hu,hv]

theorem electrons_matrix (Z : Type) [Fintype Z] [DecidableEq Z] :
    levels (electrons Z) = species (Magnet.mass Z) false := by
  rw [species_diag]; simp [levels,electrons,kind]

theorem rest_matrix (a : T) :
    levels (D.restCount a) = ∑ c ∈ univ.erase a, D.sizeAt c false := by
  rw [restCount,levels_sub,electrons_matrix,D.inside_matrix,← D.sizes,
    ← sum_erase_add _ (fun c => D.sizeAt c false) (mem_univ a),add_sub_cancel_right]

omit [Fintype T] [Fintype Z] [DecidableEq T] in
theorem inside_bound (a : T) (v : Fock Z) :
    |electrons Z v - D.restCount a v| ≤ Fintype.card (D.piece a).X := by
  have hn : 0 ≤ D.inside a v :=
    sum_nonneg fun _ _ => by split <;> simp
  rw [restCount,Pi.sub_apply,sub_sub_cancel,abs_of_nonneg hn]
  calc
    _ ≤ ∑ _ : (D.piece a).X, (1:ℝ) := sum_le_sum fun _ _ => by split <;> simp
    _ = _ := by simp

end Layout


end Embed

end Exciton
