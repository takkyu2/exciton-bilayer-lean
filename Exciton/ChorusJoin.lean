module

public import Exciton.ChorusPlace

/-! Separate a tensor product on a tree pair and remove the spectator projection on low columns. -/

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
variable {a c : T}
open scoped Kronecker

omit [Fintype T] [DecidableEq T] in
theorem duet (a c : T) (H : Mat (D.Spin a)) (K : Mat (D.Spin c)) :
    D.joinOp a c (H ⊗ₖ K) = D.perform a H * D.perform c K := by
  simp only [joinOp,Fintype.sum_prod_type,kroneckerMap_apply,perform,Matrix.sum_mul]
  simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_comm]

omit [Fintype T] [DecidableEq T] in
theorem perform_apart (he : a ≠ c) (H : Mat (D.Spin a)) (K : Mat (D.Spin c)) :
    Commute (D.perform a H) (D.perform c K) := by
  unfold perform
  apply Commute.sum_left
  intro i _
  apply Commute.sum_left
  intro j _
  apply Commute.sum_right
  intro k _
  apply Commute.sum_right
  intro l _
  exact ((D.unit_commute he i j k l).smul_left _).smul_right _

theorem singing_left (a c : T) (e : Bool) (u v : D.Config) :
    D.joinOp a c (vocal (D.piece a).left e ⊗ₖ 1) * D.spinUnit u v =
    D.singing a e * D.spinUnit u v := by
  rw [D.duet,D.perform_one,D.perform_vocal,Matrix.mul_assoc,D.proj_spin,Matrix.mul_assoc,
    D.proj_spin]

theorem singing_right (he : a ≠ c) (e : Bool) (u v : D.Config) :
    D.joinOp a c (1 ⊗ₖ vocal (D.piece c).left e) * D.spinUnit u v =
    D.singing c e * D.spinUnit u v := by
  rw [D.duet,(D.perform_apart he _ _).eq,D.perform_one,D.perform_vocal,Matrix.mul_assoc,
    D.proj_spin,Matrix.mul_assoc,D.proj_spin]

end Embed.Layout

end Exciton
