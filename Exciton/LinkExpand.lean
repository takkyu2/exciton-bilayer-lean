module

public import Exciton.LinkMatrix

/-! Reversal conjugates the phase and summing multiplicities takes place before the quadratic resolvent. -/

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
variable {F ι : Type} [Fintype F] [DecidableEq ι]
    {u : Net Z F} {i : ι} {α : F → ι} {ψ : F → ℝ}

theorem single_reverse (x y : Z) (w θ : ℝ) :
    singleLink y x (weight w (-θ)) = singleLink x y (weight w θ) := by
  simp only [singleLink,conjTranspose_smul,bond_adj,Complex.star_def,weight_conj,neg_neg,add_comm]

omit [Fintype F] in
theorem single_sum (x y : Z) (s : Finset F) (w : F → ℝ) (θ : ℝ) :
    singleLink x y (weight (∑ r ∈ s, w r) θ) =
      ∑ r ∈ s, singleLink x y (weight (w r) θ) := by
  simp only [singleLink,weight,Complex.ofReal_sum,Finset.sum_mul,Finset.sum_smul,
    conjTranspose_sum,sum_neg_distrib,sum_add_distrib]

omit [DecidableEq X] [DecidableEq Y] in
theorem matrix_terms (p : X → Z) (q : Y → Z) (u : Net Z F) (α : F → ι) (i : ι) (θ : ℝ) :
    matrixLink p q (entries p q u α i) θ =
      ∑ r with α r = i, ∑ x, ∑ y, if connects (p x) (q y) u r then
        singleLink (p x) (q y) (weight (u.amp r) θ) else 0 := by
  simp only [matrixLink,entries,of_apply,Complex.ofReal_re,single_sum]
  rw [sum_comm (s:=univ.filter fun r => α r = i)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s:=univ.filter fun r => α r = i)]
  refine sum_congr rfl fun y _ => sum_congr rfl fun r _ => ?_
  split <;> simp [singleLink,weight]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype F] [DecidableEq ι] in
theorem UniformPhase.value (h : UniformPhase p q u α i ψ θ) {r : F}
    (hr : α r = i) (ht : connects (p x) (q y) u r) :
    singleLink (p x) (q y) (weight (u.amp r) θ) = link u ψ r := by
  rw [link]
  rcases ht with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb,(h r hr x y).1 ha hb]
  rw [ha,hb,(h r hr x y).2 ha hb,single_reverse]


end Embed

end Exciton
