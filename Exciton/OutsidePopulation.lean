module

public import Exciton.SectionSum

/-! Exact residual particle coordinates for a set of omitted islands. -/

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

def resident (a : T) (b : Bool) (v : Fock Z) : ℝ :=
  ∑ x, if (D.piece a).p x ∈ (if b then v.2 else v.1) then (1:ℝ) else 0

def remaining (s : Finset T) (b : Bool) (v : Fock Z) :=
  (kind b v : ℝ) - ∑ a ∈ s, D.resident a b v

omit [Fintype T] [DecidableEq T] in
theorem resident_matrix (a : T) (b : Bool) : levels (D.resident a b) = D.sizeAt a b := by
  rw [sizeAt,population_ship]
  ext ⟨u,v⟩ ⟨i,j⟩
  cases b <;> by_cases hu : u = i <;> by_cases hv : v = j <;>
    simp [species,channel,levels,resident,Matrix.sum_apply,singleHop_diag,kroneckerMap_apply,
      hu,hv]

theorem remaining_matrix (s : Finset T) (b : Bool) :
    levels (D.remaining s b) = ∑ c ∈ univ \ s, D.sizeAt c b := by
  apply add_right_cancel (b:=∑ a ∈ s, D.sizeAt a b)
  rw [sum_sdiff (subset_univ s),D.sizes,species_diag]
  simp_rw [← D.resident_matrix]
  ext i j
  by_cases he : i = j <;> simp [levels,remaining,Matrix.sum_apply,he]

omit [Fintype T] [Fintype Z] [DecidableEq T] in
theorem remaining_bound (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (s : Finset T) (b : Bool) (v : Fock Z) :
    |(kind b v:ℝ) - D.remaining s b v| ≤ s.card * (K:ℝ) := by
  have hn (a : T) : 0 ≤ D.resident a b v :=
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  rw [remaining,sub_sub_cancel,abs_of_nonneg (sum_nonneg fun a _ => hn a)]
  calc
    _ ≤ ∑ _a ∈ s, (K:ℝ) := by
      refine sum_le_sum fun a _ => ?_
      calc
        _ ≤ ∑ _ : (D.piece a).X, (1:ℝ) := sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ ≤ _ := by simpa using hK a
    _ = _ := by simp

end Layout

end Embed

end Exciton
