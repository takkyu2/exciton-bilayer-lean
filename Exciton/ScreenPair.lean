module

public import Exciton.ExteriorGas

/-! Even embedding on two distinct islands, with explicit linear and adjoint laws. -/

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
variable {a c : T} {J : Type}

def insertPair (a c : T) (e : D.Spin a × D.Spin c ≃ J) :
    Mat J →ₗ[ℂ] Mat (Fock Z) where
  toFun := fun M => D.joinOp a c (M.submatrix e e)
  map_add' M N := by
    simp only [joinOp,Matrix.submatrix_apply,Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' z M := by
    simp only [joinOp,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,← smul_smul,
      RingHom.id_apply,Finset.smul_sum]

omit [Fintype T] [DecidableEq T] in
theorem insert_based (ha : a ∈ s) (hc : c ∈ s) (e : D.Spin a × D.Spin c ≃ J) (L : Mat J) :
    Based D.label s (D.insertPair a c e L) := by
  change Based D.label s (D.joinOp _ _ _)
  exact Based.sum _ fun _ _ => Based.sum _ fun _ _ =>
    ((D.unit_based (e:=id) ha _ _).times (D.unit_based (e:=id) hc _ _)).coeff _

omit [Fintype T] [DecidableEq T] in
theorem insert_star (ha : a ≠ c) (e : D.Spin a × D.Spin c ≃ J) (L : Mat J) :
    (D.insertPair a c e L)ᴴ = D.insertPair a c e Lᴴ := by
  change (D.joinOp a c (L.submatrix e e))ᴴ = D.joinOp a c (Lᴴ.submatrix e e)
  simp only [joinOp,conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,
    D.unit_star,Matrix.submatrix_apply,Matrix.conjTranspose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [(D.unit_commute ha _ _ _ _).eq]

end Embed.Layout

end Exciton
