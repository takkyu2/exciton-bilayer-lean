module

public import Exciton.Model

/-! Rectangular intertwining, including exponentials and the cyclic trace identity. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

open NormedSpace
open scoped Matrix.Norms.Operator

variable {I J : Type} [Fintype I] [Fintype J] {V : Matrix I J ℂ}
    {A C : Mat I} {B D : Mat J}

def Through (V : Matrix I J ℂ) (A : Mat I) (B : Mat J) := A * V = V * B

theorem Through.one [DecidableEq I] [DecidableEq J] : Through V 1 1 := by
  simp [Through]

theorem Through.zero : Through V 0 0 := by simp [Through]

theorem Through.add (h : Through V A B) (k : Through V C D) : Through V (A+C) (B+D) := by
  rw [Through,Matrix.add_mul,h,k,Matrix.mul_add]

theorem Through.sub (h : Through V A B) (k : Through V C D) : Through V (A-C) (B-D) := by
  rw [Through,Matrix.sub_mul,h,k,Matrix.mul_sub]

theorem Through.neg (h : Through V A B) : Through V (-A) (-B) := by
  rw [Through,Matrix.neg_mul,h,Matrix.mul_neg]

theorem Through.mul (h : Through V A B) (k : Through V C D) : Through V (A*C) (B*D) := by
  rw [Through,Matrix.mul_assoc,k,← Matrix.mul_assoc,h,Matrix.mul_assoc]

theorem Through.smul (h : Through V A B) (a : ℂ) : Through V (a • A) (a • B) := by
  rw [Through,Matrix.smul_mul,h,Matrix.mul_smul]

theorem Through.real (h : Through V A B) (a : ℝ) : Through V (a • A) (a • B) := by
  simp only [← Complex.coe_smul]
  exact h.smul _

theorem Through.sum {E : Type} (s : Finset E) {f : E → Mat I} {g : E → Mat J}
    (h : ∀ i ∈ s, Through V (f i) (g i)) : Through V (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Through,Matrix.sum_mul,Matrix.mul_sum]
  exact sum_congr rfl h

variable [DecidableEq I] [DecidableEq J]

theorem Through.pow (h : Through V A B) (n : ℕ) : Through V (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Through.one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Through.exp (h : Through V A B) : Through V (exp A) (exp B) := by
  let f : Mat I →ₗ[ℂ] Matrix I J ℂ :=
    ⟨⟨fun X => X * V,fun _ _ => Matrix.add_mul ..⟩,fun _ _ => Matrix.smul_mul ..⟩
  let g : Mat J →ₗ[ℂ] Matrix I J ℂ :=
    ⟨⟨fun X => V * X,fun _ _ => Matrix.mul_add ..⟩,fun _ _ => Matrix.mul_smul ..⟩
  have h₁ := (expSeries_hasSum_exp (𝕂 := ℂ) A).map f.toAddMonoidHom
    f.continuous_of_finiteDimensional
  have h₂ := (expSeries_hasSum_exp (𝕂 := ℂ) B).map g.toAddMonoidHom
    g.continuous_of_finiteDimensional
  apply h₁.unique
  apply h₂.congr_fun
  intro n
  simp only [Function.comp_apply,expSeries_apply_eq]
  exact (h.pow n).smul ((n.factorial : ℂ)⁻¹)

theorem through_trace (ha : Through V A B)
    (hc : C = V * D * Vᴴ) : (exp A * C).trace = (Vᴴ * V * exp B * D).trace := by
  rw [hc,← Matrix.mul_assoc,← Matrix.mul_assoc,ha.exp,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

end Exciton
