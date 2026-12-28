module

public import Exciton.FlavourCharge

/-! The local species Lie algebra in a heterogeneous partition. -/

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

def localSum (F : Z → Mat (Fock Z)) (a : T) :=
  ∑ x with D.label x = a, F x

def raiser (a : T) := D.localSum upAt a

omit [Fintype T] in
theorem local_p (a : T) (F : Z → Mat (Fock Z)) :
    D.localSum F a = ∑ x, F ((D.piece a).p x) := by
  have he : (univ.filter fun x => D.label x = a) = univ.image (D.piece a).p := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact (D.range a z).symm
  rw [localSum,he,sum_image (D.piece a).injective.injOn]

omit [Fintype T] in
theorem q_sum (a : T) : D.localQ a = D.localSum chargeAt a := by
  rw [localQ,sizeAt,sizeAt,population_ship,population_ship,local_p]
  simp_rw [chargeAt,psi_same]
  ext i j
  simp [species,channel,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul,sum_sub_distrib]

omit [Fintype T] in
theorem raiser_spin (a : T) (x : Z) :
    bracket (D.raiser a) (upAt x)ᴴ = if D.label x = a then chargeAt x else 0 := by
  rw [raiser,localSum,Virtual.opposite,map_sum,← sum_neg_distrib]
  simp_rw [← Virtual.opposite _ (upAt x)ᴴ]
  simp [spin_lie]

omit [Fintype T] in
theorem raising (a : T) : bracket (D.raiser a) (D.localQ a) = -((2:ℂ) • D.raiser a) := by
  rw [D.q_sum,localSum,map_sum,raiser,localSum,Finset.smul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [Virtual.opposite,map_sum,← sum_neg_distrib]
  simp only [← Virtual.opposite _ (chargeAt x),spin_high]
  rw [sum_ite_eq',ite_eq_left hx]

omit [Fintype T] in
theorem raiser_pair (a c : T) :
    bracket (D.raiser a) (D.raiser c)ᴴ = if c = a then D.localQ c else 0 := by
  rw [show D.raiser c = ∑ x with D.label x = c, upAt x from rfl,conjTranspose_sum,map_sum,
    D.q_sum,localSum]
  by_cases he : c = a
  · rw [ite_eq_left he]
    exact sum_congr rfl fun x hx => (D.raiser_spin _ _).trans
      (ite_eq_left ((mem_filter.mp hx).2.trans he))
  rw [ite_eq_right he]
  exact sum_eq_zero fun x hx => (D.raiser_spin _ _).trans
    (ite_eq_right fun h => he ((mem_filter.mp hx).2.symm.trans h))

end Layout

end Embed

end Exciton
