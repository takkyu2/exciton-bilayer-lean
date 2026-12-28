module

public import Exciton.PassageSmall

/-! Local functions of the two particle populations by finite spectral interpolation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Based

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder

open Defect
variable {T Z : Type} [Fintype Z] [DecidableEq Z] {s : Finset T}
    {j : Z → T} {f g : Fock Z → ℝ}

theorem diag_product {E : Type} (u : Finset E) (w : E → Fock Z → ℂ)
    (h : ∀ a ∈ u, Based j s (diagonal (w a))) :
    Based j s (diagonal fun i => ∏ a ∈ u, w a i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (Based.one (j:=j) (s:=s))
  | @insert a u ha ih =>
    simp_rw [prod_insert ha]
    rw [← diagonal_mul_diagonal]
    exact (h a (mem_insert_self ..)).times (ih fun b hb => h b (mem_insert_of_mem hb))

theorem pin_level (h : Based j s (levels f)) (u : ℝ) :
    Based j s (diagonal fun i => if f i = u then (1:ℂ) else 0) := by
  classical
  let L := (univ.image f).erase u
  let w (x : ℝ) (i : Fock Z) : ℂ := ((u:ℂ)-x)⁻¹ * (f i-x)
  have he (i : Fock Z) : (if f i = u then (1:ℂ) else 0) = ∏ x ∈ L, w x i := by
    split
    next hi =>
      symm
      refine prod_eq_one fun x hx => ?_
      have hux : (u:ℂ) ≠ x := by exact_mod_cast (mem_erase.mp hx).1.symm
      dsimp only [w]
      rw [hi,inv_mul_cancel₀ (sub_ne_zero.mpr hux)]
    next hi =>
      exact (prod_eq_zero (i:=f i) (mem_erase.mpr ⟨hi,mem_image_of_mem f (mem_univ _)⟩)
        (by simp [w])).symm
  simp_rw [he]
  refine diag_product L w fun x _ => ?_
  convert (h.sub (Based.one.coeff (x:ℂ))).coeff ((u:ℂ)-x)⁻¹ using 1
  ext a b
  by_cases h' : a = b <;> simp [Defect.levels,w,h']

theorem joint_levels (hf : Based j s (levels f)) (hg : Based j s (levels g))
    (w : ℝ → ℝ → ℂ) : Based j s (diagonal fun i => w (f i) (g i)) := by
  classical
  let P (a : Fock Z → ℝ) (x : ℝ) : Mat (Fock Z) := diagonal fun i => if a i = x then 1 else 0
  have he : (diagonal fun i => w (f i) (g i)) =
      ∑ a ∈ univ.image f, ∑ b ∈ univ.image g, w a b • (P f a * P g b) := by
    ext i k
    by_cases hi : i = k
    · subst k
      simp [P,diagonal_mul_diagonal,Matrix.sum_apply,mul_ite,
        mem_image_of_mem f (mem_univ i),mem_image_of_mem g (mem_univ i)]
    simp [P,diagonal_mul_diagonal,Matrix.sum_apply,hi]
  rw [he]
  exact Based.sum _ fun a _ => Based.sum _ fun b _ =>
    ((hf.pin_level a).times (hg.pin_level b)).coeff _

end Embed.Based

end Exciton
