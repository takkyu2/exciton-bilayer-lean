module

public import Exciton.SpinRotations

/-! The entire ground multiplet is a singlet under rotations of the two transformed species. -/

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

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}
open Rotation Orbital

omit [Fintype T] in
theorem raiser_hop (a : T) (x y : Z) :
    bracket (D.raiser a) (bondOp x y) =
      (if D.label x = a then psi (x,false) (y,true) else 0) -
      (if D.label y = a then psi (x,false) (y,true) else 0) := by
  rw [raiser,localSum,Virtual.opposite,map_sum,← sum_neg_distrib]
  simp_rw [← Virtual.opposite _ (bondOp x y),spin_bracket]
  simp [sum_sub_distrib]

omit [Fintype T] in
theorem raiser_internal (a : T) {x y : Z} (he : D.label x = D.label y) :
    Commute (D.raiser a) (bondOp x y) :=
  sub_eq_zero.mp (show bracket (D.raiser a) (bondOp x y) = 0 by rw [D.raiser_hop,he,sub_self])

omit [Fintype T] in
theorem raiser_energy (a c : T) :
    Commute (D.raiser a) (D.A c) := by
  unfold A Island.localH isolated localEnergy path
  rw [conjTranspose_sum]
  apply Commute.sub_right _ ((Commute.one_right _).smul_right _)
  apply Commute.sub_right
  · exact (Commute.sum_right _ _ _ fun _ _ => Commute.sum_left _ _ _
      fun _ _ => spin_site ..).smul_right _
  apply Commute.add_right
  · exact Commute.sum_right _ _ _ fun _ _ =>
      (D.raiser_internal a ((D.label_p ..).trans (D.label_p ..).symm)).smul_right _
  apply Commute.sum_right
  intro i _
  rw [conjTranspose_smul,bond_adj]
  exact (D.raiser_internal a ((D.label_p ..).trans (D.label_p ..).symm)).smul_right _

omit [Fintype T] in
theorem raiser_proj (a c : T) :
    Commute (D.raiser a) (D.P c) :=
  ((D.base c).well.projection_commutes (D.raiser_energy a c).symm).symm

omit [Fintype T] in
theorem raiser_low (a : T) : D.raiser a * D.P a = 0 := by
  have hh := congrArg (fun X => X * D.P a) (D.raising a)
  change (D.raiser a * D.localQ a - D.localQ a * D.raiser a) * D.P a =
    -((2:ℂ) • D.raiser a) * D.P a at hh
  rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,D.q_low,
    (D.raiser_proj a a).eq,← Matrix.mul_assoc,D.q_low,
    Matrix.mul_zero,Matrix.zero_mul,sub_zero,Matrix.neg_mul,Matrix.smul_mul,
    eq_neg_iff_add_eq_zero,zero_add] at hh
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

end Layout

end Embed

end Exciton
