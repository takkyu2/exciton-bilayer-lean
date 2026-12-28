module

public import Exciton.RelateWell

/-! Decompose a placed contact into its two isolated terms and a real physical matrix of hopping amplitudes. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}

def matrixLink (p : X → Z) (q : Y → Z) (C : Matrix X Y ℂ) (θ : ℝ) :=
  ∑ x, ∑ y, singleLink (p x) (q y) (weight (C x y).re θ)

def linkPath (p : X → Z) (q : Y → Z) (C : Matrix X Y ℂ) (θ : ℝ) :=
  ∑ x, ∑ y, weight (C x y).re θ • bondOp (p x) (q y)

omit [DecidableEq X] [DecidableEq Y] in
theorem matrixLink_eq (p : X → Z) (q : Y → Z) (C : Matrix X Y ℂ) (θ : ℝ) :
    matrixLink p q C θ = -(linkPath p q C θ + (linkPath p q C θ)ᴴ) := by
  simp only [matrixLink,linkPath,singleLink,conjTranspose_sum,sum_add_distrib,sum_neg_distrib]

omit [DecidableEq X] [DecidableEq Y] in
theorem joined_path (p : X → Z) (q : Y → Z) (g : Net X E) (f : Net Y R)
    (C : Matrix X Y ℂ) (t θ : ℝ) :
    path (Sum.elim p q) (joinedNet g f C t) (across θ) =
      path p g 0 + (path q f 0 + t • linkPath p q C θ) := by
  simp only [path,joinedNet,across,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Pi.zero_apply,linkPath,Finset.smul_sum]
  congr 2
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [weight,weight,← Complex.coe_smul,Complex.ofReal_mul,mul_assoc,mul_smul]

theorem joined_term (p : X → Z) (q : Y → Z) (g : Net X E) (f : Net Y R)
    (U : ℝ) (C : Matrix X Y ℂ) (t θ : ℝ) :
    (U • ∑ i, siteOp (Sum.elim p q i)) -
      (path (Sum.elim p q) (joinedNet g f C t) (across θ) +
        (path (Sum.elim p q) (joinedNet g f C t) (across θ))ᴴ) - reference g f U • 1 =
      isolated p g U + isolated q f U + t • matrixLink p q C θ := by
  have he : reference g f U = bottom (atHalf_hermitian g U) + bottom (atHalf_hermitian f U) := by
    unfold reference chargeBase; ring
  simp only [he,joined_path,isolated,localEnergy,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    matrixLink_eq,conjTranspose_add,conjTranspose_smul,star_trivial,smul_add,smul_neg,add_smul]
  abel


end Embed

end Exciton
