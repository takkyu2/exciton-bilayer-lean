module

public import Exciton.LieRoots

/-! Resolve nested commutators into paths of finite interaction labels. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
variable {E : Type} [Fintype E] {R V F : E → Mat I}

def chain (R : E → Mat I) : {n : ℕ} → (Fin n → E) → Mat I → Mat I
  | 0, _, A => A
  | _+1, u, A => chain R (Fin.tail u) (bracket (R (u 0)) A)

omit [Fintype E] in
theorem chain_cons (R : E → Mat I) {n : ℕ} (u : Fin n → E) (e : E) (A : Mat I) :
    chain R (Fin.cons e u) A = chain R u (bracket (R e) A) := by
  rw [chain,Fin.cons_zero,Fin.tail_cons]

omit [Fintype E] in
@[simp] theorem chain_zero (R : E → Mat I) {n : ℕ} (u : Fin n → E) :
    chain R u 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain,map_zero,ih]

theorem series_words {n : ℕ} {M : Type} [AddCommMonoid M] (f : (Fin (n+1) → E) → M) :
    ∑ u, f u = ∑ e, ∑ u : Fin n → E, f (Fin.cons e u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => E)).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem chain_sum (R : E → Mat I) (n : ℕ) (A : Mat I) :
    nest (∑ e, R e) n A = ∑ u : Fin n → E, chain R u A := by
  induction n generalizing A with
  | zero => rw [nest_zero,Fintype.sum_subsingleton _ Fin.elim0]; rfl
  | succ n ih =>
    rw [nest_inner,bracket_sum,nest_sum,series_words]
    simp_rw [chain_cons,ih]


end Circuit

end Exciton
