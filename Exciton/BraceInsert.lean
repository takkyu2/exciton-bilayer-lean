module

public import Exciton.ScreenPair

/-! The two-island insertion is a contractive star homomorphism, with its own support projection. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)

variable {a c : T} {Y : Type}

omit [Fintype T] [DecidableEq T] in
theorem double_product (ha : a ≠ c)
    (i j k l : D.Spin a × D.Spin c) :
    (D.unit a i.1 j.1 * D.unit c i.2 j.2) * (D.unit a k.1 l.1 * D.unit c k.2 l.2) =
      if j = k then D.unit a i.1 l.1 * D.unit c i.2 l.2 else 0 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (D.unit c i.2 j.2),
    (D.unit_commute ha k.1 l.1 i.2 j.2).symm.eq,Matrix.mul_assoc (D.unit a k.1 l.1),
    ← Matrix.mul_assoc,D.unit_times,D.unit_times]
  by_cases hj : j.1 = k.1
  · by_cases hk : j.2 = k.2
    · simp [Prod.ext hj hk]
    simp [hj,hk,show j ≠ k from fun h => hk (congrArg Prod.snd h)]
  simp [hj,show j ≠ k from fun h => hj (congrArg Prod.fst h)]

omit [Fintype T] [DecidableEq T] in
theorem double_mul (ha : a ≠ c) (A B : Mat (D.Spin a × D.Spin c)) :
    D.joinOp a c A * D.joinOp a c B = D.joinOp a c (A*B) := by
  rw [joinOp,joinOp,joinOp,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum,smul_mul_smul_comm,D.double_product ha,smul_ite,smul_zero,
    Matrix.mul_apply,Finset.sum_smul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp

omit [Fintype T] [DecidableEq T] in
theorem insert_mul [Fintype Y] (ha : a ≠ c) (e : D.Spin a × D.Spin c ≃ Y)
    (A B : Mat Y) : D.insertPair a c e (A*B) = D.insertPair a c e A * D.insertPair a c e B := by
  change D.joinOp a c ((A*B).submatrix e e) =
    D.joinOp a c (A.submatrix e e) * D.joinOp a c (B.submatrix e e)
  rw [D.double_mul ha]
  refine congrArg (D.joinOp a c) ?_
  ext i j
  simp only [submatrix_apply,Matrix.mul_apply]
  exact (e.sum_comp (fun k => A (e i) k * B k (e j))).symm

omit [Fintype T] [DecidableEq T] in
theorem insert_pair_norm [Fintype Y] [DecidableEq Y] (ha : a ≠ c)
    (e : D.Spin a × D.Spin c ≃ Y) (A : Mat Y) : ‖D.insertPair a c e A‖ ≤ ‖A‖ := by
  let W : Mat Y →⋆ₙₐ[ℂ] Mat (Fock Z) :=
    { D.insertPair a c e with
      map_zero' := map_zero (D.insertPair a c e)
      map_mul' := D.insert_mul ha e
      map_star' := fun X => (D.insert_star ha e X).symm }
  exact NonUnitalStarAlgHom.norm_apply_le W A

end Embed.Layout

end Exciton
