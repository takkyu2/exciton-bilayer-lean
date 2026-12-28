module

public import Exciton.ForceSet

/-! The common kernel projection has no states beyond the spin labels. -/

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

def baseConfig : D.Config := fun a =>
  ⟨(D.piece a).left.card,mem_Icc.mpr ⟨(D.piece a).major,le_rfl⟩⟩

omit [Fintype T] in
theorem resolve (ha : a ∉ s) (u : D.Config) :
    D.units s u u * D.P a =
      ∑ i : D.Spin a, D.units (insert a s) (D.put u a i) (D.put u a i) := by
  rw [← D.unit_proj,Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have ht : D.units s (D.put u a i) (D.put u a i) = D.units s u u := by
    rw [D.unaffected ha]
    have hh := congrArg Matrix.conjTranspose (D.unaffected ha u u i)
    rwa [D.units_star,D.units_star] at hh
  rw [D.units_add ha,ht,(D.apart_unit ha u u i i).symm.eq]
  simp [put]

omit [Fintype T] in
theorem detect (s : Finset T) (hk : ∀ a ∈ s, D.P a * M = M)
    (h : ∀ u, D.units s u u * M = 0) : M = 0 := by
  induction s using Finset.induction_on with
  | empty => simpa only [D.units_empty,Matrix.one_mul] using h D.baseConfig
  | @insert a s ha ih =>
    apply ih (fun c hc => hk c (mem_insert_of_mem hc))
    intro u
    have he := congrArg (fun R => R * M) (D.resolve ha u)
    rw [Matrix.mul_assoc,hk a (mem_insert_self _ _),Matrix.sum_mul] at he
    exact he.trans (sum_eq_zero fun i _ => h _)

theorem proj_spin (a : T) (u v : D.Config) :
    D.P a * D.spinUnit u v = D.spinUnit u v := by
  rw [← D.unit_proj,Matrix.sum_mul]
  simp [D.change_one,put]

theorem force_unit (s : Finset T) (u v : D.Config) :
    D.force s * D.spinUnit u v = D.spinUnit u v := by
  induction s using Finset.induction_on with
  | empty => rw [D.force_empty,Matrix.one_mul]
  | @insert a s ha ih => rw [D.force_insert ha,Matrix.mul_assoc,D.proj_spin,ih]

theorem full_basis : D.force univ = ∑ u, D.spinUnit u u := by
  apply sub_eq_zero.mp
  refine D.detect univ ?_ ?_
  · intro a ha
    rw [Matrix.mul_sub,D.forced ha,Matrix.mul_sum]
    simp only [D.proj_spin]
  intro u
  have he := congrArg Matrix.conjTranspose (D.force_unit univ u u)
  rw [conjTranspose_mul,(D.force_cut univ).adj.eq,spinUnit,D.units_star] at he
  rw [Matrix.mul_sub,he,Matrix.mul_sum]
  change D.spinUnit u u - ∑ v, D.spinUnit u u * D.spinUnit v v = 0
  simp [D.spin_mul]

end Layout


end Embed

end Exciton
