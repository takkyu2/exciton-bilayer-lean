module

public import Exciton.ShipNest
public import Exciton.ShadeMatch

/-! Dephasing a local matrix in the normalized trace against a disjoint fermionic algebra. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {p : X → Z} {q : Y → Z} {u : X → Y}
    {A : Mat (Fock X)} {B C : Mat (Fock Z)} {D : Mat (Fock Y)}

omit [Fintype Y] in
theorem diagonal_counts (v : Fock Y → ℂ) : Conserves counts (diagonal v) := by
  intro i j h
  by_cases he : i = j
  · rw [he]
  simp [he] at h

omit [Fintype Y] in
theorem dot_counts (i : Fock Y) : Conserves counts (Matrix.single i i (1:ℂ)) := by
  intro x y h
  by_cases hx : x = i
  · by_cases hy : y = i
    · rw [hx,hy]
    simp [Ne.symm hy] at h
  simp [Ne.symm hx] at h

theorem dephase {I : Type} [DecidableEq I] [Fintype I] (A : Mat I) :
    ∑ i, Matrix.single i i (1:ℂ) * A * Matrix.single i i 1 = diagonal A.diag := by
  ext i j
  simp [Matrix.sum_apply,Matrix.single_apply,ite_and,
    diagonal_apply,eq_comm]

theorem erase_dot {I : Type} [DecidableEq I] [Fintype I] {A D P : Mat I}
    (hp : P * P = P) (ha : Commute A P) :
    (A * (P * D * P)).trace = (P * (A * D)).trace := by
  rw [← Matrix.mul_assoc,trace_mul_comm _ P,← Matrix.mul_assoc A,
    ← Matrix.mul_assoc P,← Matrix.mul_assoc P,ha.symm.eq,Matrix.mul_assoc A,hp,← ha.symm.eq,Matrix.mul_assoc]

theorem erase_second (hp : Function.Injective p) (hq : Function.Injective q)
    (he : Function.Injective (Sum.elim p q)) (A : Mat (Fock X)) (D : Mat (Fock Y)) :
    (ship hp A * ship hq (diagonal D.diag)).trace = (ship hp A * ship hq D).trace := by
  have hh (i : Fock Y) : Commute (ship hp A) (ship hq (Matrix.single i i (1:ℂ))) :=
    even_commute hp hq he (counts_shade (dot_counts i)) A
  have hk (i : Fock Y) : ship hq (Matrix.single i i (1:ℂ)) * ship hq (Matrix.single i i (1:ℂ)) =
      ship hq (Matrix.single i i (1:ℂ)) := by
    rw [← ship_mul,Matrix.single_mul_single_same,one_mul]
  rw [← dephase,ship_sum,Matrix.mul_sum,trace_sum]
  simp only [ship_mul,erase_dot (hk _) (hh _),← trace_sum,← Matrix.sum_mul,← ship_sum,
    full_diagonal,ship_one,one_mul]

end Embed

end Exciton
