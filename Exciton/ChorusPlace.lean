module

public import Exciton.ChorusFrame

/-! Action of the signed physical pair sum on a local projector in an arbitrary Fock ordering. -/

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

def singing (a : T) (e : Bool) :=
  ∑ x, color (D.piece a).left x • ferry ((D.piece a).p x) e

omit [Fintype T] [DecidableEq T] in
theorem singing_ship (a : T) (e : Bool) :
    D.singing a e = ship (D.piece a).injective (chorus (D.piece a).left e) := by
  simp only [singing,chorus,ship_sum,ship_smul,ship_ferry]

omit [Fintype T] [DecidableEq T] in
theorem singing_based (ha : a ∈ s) (e : Bool) : Based D.label s (D.singing a e) := by
  refine Based.sum _ fun x _ => (Based.pair ?_ e).coeff _
  rw [D.label_p]; exact ha

omit [Fintype T] [DecidableEq T] in
theorem singing_norm (a : T) (e : Bool) :
    ‖D.singing a e‖ ≤ (Fintype.card (D.piece a).X:ℝ) := by
  apply (norm_sum_le ..).trans
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun x _ => ?_).trans_eq (by simp)
  rw [norm_smul,show ‖color (D.piece a).left x‖ = 1 by
    unfold color; split <;> simp,one_mul]
  apply ferry_norm

def perform (a : T) (H : Mat (D.Spin a)) :=
  ∑ i, ∑ j, H i j • D.unit a i j

omit [Fintype T] [DecidableEq T] in
theorem perform_one (a : T) : D.perform a 1 = D.P a := by
  rw [← D.unit_proj]
  simp [perform,Matrix.one_apply,ite_smul]

omit [Fintype T] [DecidableEq T] in
theorem perform_vocal (a : T) (e : Bool) :
    D.perform a (vocal (D.piece a).left e) = D.singing a e * D.P a := by
  have hx := congrArg (ship (D.piece a).injective)
    (chorus_on_proj (D.piece a).positive (D.piece a).two e)
  rw [D.singing_ship,← D.unit_proj]
  simp only [ship_mul,ship_sum,ship_smul] at hx
  exact hx.symm

end Embed.Layout

end Exciton
