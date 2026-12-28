module

public import Exciton.TwoDirections

/-! Smooth tensor calculus and decoupled heat. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {K D M N : ℝ → Mat I} {P : J → Mat I} {s t U β : ℝ}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem mat {A : F → Mat I}
    (h : ∀ i j, ContDiff ℝ ∞ (fun s => A s i j)) : ContDiff ℝ ∞ A := by
  have he : A = fun s => ∑ i, ∑ j, A s i j • (Matrix.single i j (1:ℂ) : Mat I) := by
    ext s i j
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
  rw [he]
  fun_prop

omit [DecidableEq I] in
theorem entry {A : F → Mat I} (ha : ContDiff ℝ ∞ A) (i j : I) :
    ContDiff ℝ ∞ fun s => A s i j :=
  ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff).comp ha

theorem tensor {A B : F → Mat I} (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ fun s => cross (A s) (B s) := by
  apply mat
  intro i j
  exact (entry ha i.1 j.1).mul (conj_smooth.comp (entry hb i.2 j.2))

theorem thermal {A : F → Mat I} (ha : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ fun s => exp (A s) := by
  have h : ContDiff ℝ ∞ (exp : Mat I → Mat I) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (NormedSpace.exp_analytic (𝕂 := ℝ) (𝔸 := Mat I) x).contDiffAt
  exact h.comp ha

def decoupled (A B : Mat I) := cross A 1 + cross 1 B

def first (I : Type) [Fintype I] [DecidableEq I] : Mat I →+* Mat (I × I) where
  toFun A := cross A 1
  map_zero' := by simp [cross]
  map_one' := cross_one
  map_add' := by simp [cross,add_kronecker]
  map_mul' := by intro A B; simp [cross_mul]

def second (I : Type) [Fintype I] [DecidableEq I] : Mat I →+* Mat (I × I) where
  toFun A := cross 1 A
  map_zero' := by ext; simp [cross,kroneckerMap_apply]
  map_one' := cross_one
  map_add' := by simp [cross,kronecker_add]
  map_mul' := by intro A B; simp [cross_mul]

theorem independent (A B : Mat I) (t : ℝ) :
    exp (t • decoupled A B) = cross (exp (t • A)) (exp (t • B)) := by
  have h₁ : Continuous (first I) :=
    (tensor (contDiff_id (E := Mat I)) contDiff_const).continuous
  have h₂ : Continuous (second I) :=
    (tensor contDiff_const (contDiff_id (E := Mat I))).continuous
  have h : Commute (cross (t • A) 1) (cross 1 (t • B)) := by
    simp [Commute,SemiconjBy,cross_mul]
  have hs : t • decoupled A B = cross (t • A) 1 + cross 1 (t • B) := by
    simp [decoupled,cross,smul_add,smul_kronecker,kronecker_smul]
  have e₁ : cross (exp (t • A)) 1 = exp (cross (t • A) 1) := map_exp (first I) h₁ _
  have e₂ : cross 1 (exp (t • B)) = exp (cross 1 (t • B)) := map_exp (second I) h₂ _
  rw [hs,Matrix.exp_add_of_commute _ _ h,← e₁,← e₂,cross_mul,mul_one,one_mul]

end Winding

end Exciton
