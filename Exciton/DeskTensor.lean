module

public import Exciton.SpinNetwork

/-! Heterogeneous finite tensor products on a dependent product of bases. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open Cold Embed
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {a b i j : I}
    {A B : (i : I) → Mat (X i)}

abbrev Word (X : I → Type) := (i : I) → X i

def tensor (A : (i : I) → Mat (X i)) : Mat (Word X) :=
  Matrix.of fun u v => ∏ i, A i (u i) (v i)

omit [DecidableEq I] [(i : I) → Fintype (X i)] [(i : I) → DecidableEq (X i)] in
theorem tensor_at (A : (i : I) → Mat (X i)) (u v : Word X) :
    tensor A u v = ∏ i, A i (u i) (v i) := rfl

omit [(i : I) → DecidableEq (X i)] in
theorem tensor_mul (A B : (i : I) → Mat (X i)) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext u v
  simp only [Matrix.mul_apply,tensor_at,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i w => A i (u i) w * B i w (v i))).symm

omit [DecidableEq I] in
theorem tensor_one (X : I → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :
    tensor (X:=X) (fun _ => 1) = 1 := by
  ext u v
  rw [tensor_at,Matrix.one_apply]
  by_cases he : u=v
  · subst v; simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [ite_eq_right he]
  exact prod_eq_zero (mem_univ i) (by simp [hi])

omit [(i : I) → DecidableEq (X i)] in
theorem tensor_trace (A : (i : I) → Mat (X i)) :
    (tensor A).trace = ∏ i, (A i).trace := by
  exact (Fintype.prod_sum (fun i x => A i x x)).symm

omit [DecidableEq I] [(i : I) → Fintype (X i)] [(i : I) → DecidableEq (X i)] in
theorem tensor_adj (A : (i : I) → Mat (X i)) :
    (tensor A)ᴴ = tensor (fun i => (A i)ᴴ) := by
  ext u v
  simp only [tensor_at,conjTranspose_apply,Complex.star_def,map_prod]

end Desk

end Exciton
