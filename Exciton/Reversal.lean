module

public import Exciton.Ratio

/-! Symmetry of the zero-angle generator, also at imaginary charge sources. Hermiticity for real weights. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {p : Bool}
    {K : Op (Mode X)} {z : Source} {β U : ℝ} {A B : E → ℝ} {w : ℂ} {l : E → ℂ}

theorem raw_turn (d : Pairing X) (x : X) (b p : Bool) :
    (raw d x b p)ᵀ = raw d x b (!p) := by
  unfold raw
  rw [bit_transpose]
  cases d.high x <;> cases p <;> rfl

theorem field_turn (d : Pairing X) (x : X) (b p : Bool) :
    (field d x b p)ᵀ = field d x b (!p) := by
  unfold field
  split_ifs <;> simp [raw_turn]

theorem step_turn (d : Pairing X) (x y : X) (b : Bool) :
    (step d x y b)ᵀ = step d y x b := by simp [step,field_turn]

theorem interaction_commute (d : Pairing X) (x : X) :
    Commute (step d x x false) (1 - step d x x true) := by
  have h (p : Bool) : Commute (step d x x false) (field d x true p) := by
    have ha (q : Bool) : anti (field d x false q) (field d x true p) = 0 := by
      simp [field_local]
    change field d x false true * field d x false false * field d x true p =
      field d x true p * (field d x false true * field d x false false)
    rw [Matrix.mul_assoc,eq_neg_of_add_eq_zero_left (ha false),Matrix.mul_neg,
      ← Matrix.mul_assoc,eq_neg_of_add_eq_zero_left (ha true),Matrix.neg_mul,neg_neg,
      Matrix.mul_assoc]
  exact (Commute.one_right _).sub_right ((h true).mul_right (h false))

theorem interaction_turn (d : Pairing X) (x : X) : (interaction d x)ᵀ = interaction d x := by
  simp only [interaction,transpose_mul,transpose_sub,transpose_one,step_turn]
  exact (interaction_commute d x).symm.eq

theorem interaction_adj (d : Pairing X) (x : X) : (interaction d x)ᴴ = interaction d x := by
  simp only [interaction,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,step_adj]
  exact (interaction_commute d x).symm.eq

theorem edge_turn (d : Pairing X) (g : Net X E) (A B : E → ℝ) (e : E) :
    (edge d g A B 0 e)ᵀ = edge d g A B 0 e := by
  simp only [edge,pairLine,phase,mul_zero,Complex.exp_zero,mul_one,transpose_add,
    transpose_smul,step_turn]
  abel

theorem kernel_turn (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ)
    (A B : E → ℝ) (β : ℝ) (z : Source) (l : E → ℂ) :
    (kernel d g Ω U A B 0 β z l)ᵀ = kernel d g Ω U A B 0 β z l := by
  simp [kernel,shifted,source,model,freeGen,drive,Matrix.transpose_sum,edge_turn,interaction_turn]

theorem model_adj (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ) (A B : E → ℝ) :
    (model d g Ω U A B 0 1)ᴴ = model d g Ω U A B 0 1 := by
  have he (e : E) : (edge d g A B 0 e)ᴴ = edge d g A B 0 e := by
    simp [edge,pairLine,phase,step_adj]
    abel
  simp [model,freeGen,drive,he,interaction_adj,Matrix.conjTranspose_sum]

theorem model_zero (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ) (A B : E → ℝ)
    (l : E → ℂ) : model d g Ω U A B 0 l = model d g Ω U 0 0 0 l := by
  simp [model,drive,edge,pairLine,phase]

end Exciton.Cold
