module

public import Exciton.EchoBilinear

/-! Mixed differences for two displacements separated by a level set. All statements are finite. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}

def Rigid (F : (I → ℝ) → ℝ) := ∀ (x : I → ℝ) (c : ℝ), F (x+fun _ => c) = F x

def bend (F : (I → ℝ) → ℝ) (x u v : I → ℝ) := diff F (x+v) u - diff F x u

def price (K : I → I → ℝ) (u v : I → ℝ) :=
  ∑ i, ∑ j, K i j * |u i| * |v j|

def strain (K : I → I → ℝ) (u v : I → ℝ) :=
  ∑ i, ∑ j, K i j * |u i - u j| * |v i - v j|

omit [Fintype I] [DecidableEq I] in
theorem bend_swap (F : (I → ℝ) → ℝ) (x u v : I → ℝ) : bend F x u v = bend F x v u :=
  diff_swap F x v u

omit [Fintype I] [DecidableEq I] in
theorem bend_add (F : (I → ℝ) → ℝ) (x u v w : I → ℝ) :
    bend F x u (v+w) = bend F x u v + bend F (x+v) u w := by
  simp only [bend,add_assoc]
  ring

omit [Fintype I] [DecidableEq I] in
theorem Rigid.bend_const (h : Rigid F) (x u v : I → ℝ) (c : ℝ) :
    bend F x (u + fun _ => c) v = bend F x u v := by
  simp only [bend,diff,← add_assoc,h _ c]

omit [Fintype I] [DecidableEq I] in
theorem Rigid.bend_const' (h : Rigid F) (x u v : I → ℝ) (c : ℝ) :
    bend F x u (v + fun _ => c) = bend F x u v := by
  rw [bend_swap,h.bend_const,bend_swap]

omit [DecidableEq I] in
theorem price_swap (he : ∀ i j, K i j = K j i) (u v : I → ℝ) :
    price K u v = price K v u := by
  rw [price,price,sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [he i j,mul_right_comm]

omit [DecidableEq I] in
theorem strain_add (K : I → I → ℝ) (v : I → ℝ)
    (he : ∀ i j, |u i-u j| = |a i-a j|+|b i-b j|) :
    strain K u v = strain K a v + strain K b v := by
  simp only [strain,he,mul_add,add_mul,sum_add_distrib]

end Knots

end Exciton
