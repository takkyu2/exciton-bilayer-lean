module

public import Exciton.FluxSquare
public import Exciton.Current

/-! Exact relation of the Gram coefficient to the physical stiffness difference. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology Weak
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β : ℝ} {A : E → ℝ} {x y z : X}
def path (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) (s : ℝ) :=
  drift g m U (s • A)

def observations (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) (x : X) :=
  O m x x

theorem path_smooth (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) :
    ContDiff ℝ ∞ (path g m U A) := by
  apply mat
  intro i j
  simp only [path,drift,kinetic,walk,Matrix.sub_apply,Matrix.add_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Matrix.sum_apply,Matrix.smul_apply,Pi.smul_apply,weight,smul_eq_mul]
  fun_prop

theorem part_real (hg : Proper g) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :
    part (drift g m U A) (drift g m U B) (observations X m) U β 1 1 0 = Z g m U β A B := by
  unfold part observations
  rw [sub_zero,zero_smul,exp_zero,cross_one,mul_one,mul_one,
    ← generator_eq hg,smul_neg,← neg_smul]
  rfl

theorem test_start (hg : Proper g) (m : ℕ) (U β : ℝ) (A : E → ℝ) (s : ℝ) :
    test (path g m U A) (observations X m) U β (fun _ => 1) s 0 =
      2 * (Z g m U β (s • A) (s • A) - Z g m U β (s • A) (s • -A)) := by
  have h₁ := part_real hg m U β
  have h₂ (B C : E → ℝ) :
      part (drift g m U B) (drift g m U C) (observations X m) U β (-1) (-1) 0 =
        Z g m U β B C := by
    rw [← h₁ B C]
    simp [part,cross,neg_kronecker,kronecker_neg]
  have h₃ (B C : E → ℝ) :
      part (drift g m U B) (drift g m U C) (observations X m) U β 1 (-1) 0 =
        -Z g m U β B C := by
    rw [← h₁ B C]
    simp [part,cross,kronecker_neg]
  have h₄ (B C : E → ℝ) :
      part (drift g m U B) (drift g m U C) (observations X m) U β (-1) 1 0 =
        -Z g m U β B C := by
    rw [← h₁ B C]
    simp [part,cross,neg_kronecker]
  have h₅ := Z_even hg m U β (s • A) (-(s • A))
  rw [neg_neg] at h₅
  simp only [test,Fintype.sum_bool,dir,vector,path,ite_true,Bool.false_eq_true,ite_false,
    h₂,h₃,h₄,h₁,neg_smul,smul_neg,Z_even hg,h₅]
  ring

theorem energy_eq (hg : Proper g) (hm : m ≤ Fintype.card X) (U : ℝ)
    (hb : 0 < β) (A : E → ℝ) :
    energy (path g m U A) (observations X m) U β (fun _ => 1) 0 =
      2 * β * Z g m U β 0 0 * (curvature g m U β A (-A) - curvature g m U β A A) := by
  have h (B : E → ℝ) : HasDerivAt (fun s : ℝ => (currentSum g m U β A B s).re)
      (deriv (currentSum g m U β A B) 0).re 0 := by
    simpa only [Complex.ofReal_zero] using
      ((currentSum_diff g m U β A B (↑(0:ℝ))).hasDerivAt.real_of_complex (z := 0))
  have he : deriv (fun s => test (path g m U A) (observations X m) U β (fun _ => 1) s 0) =
      fun s : ℝ => 2 * ((currentSum g m U β A A s).re - (currentSum g m U β A (-A) s).re) := by
    funext s
    simp only [test_start hg]
    exact (((currentSum_real hg m U β A A s).fun_sub
      (currentSum_real hg m U β A (-A) s)).const_mul 2).deriv
  rw [energy,quad,he,(((h A).fun_sub (h (-A))).const_mul 2).deriv,
    curvature_eq hg hm,curvature_eq hg hm]
  have := Z_pos g hm U β 0 0
  field_simp
  ring

end Winding

end Exciton
