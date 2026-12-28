module

public import Exciton.ProjectiveTube
public import Exciton.SimpleBottom

/-! The energy-shifted finite-volume heat converges to a rank-one projection. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Filter Topology Metric
variable {I : Type} [Fintype I] [DecidableEq I] {P A B V : Mat I} {d u t β : ℝ}

theorem diagonal_pin (i : I) : Pin (Matrix.single i i (1:ℂ)) := by
  refine ⟨by simp,by simp,fun B => ?_⟩
  have h : Matrix.single i i (1:ℂ) * B * Matrix.single i i 1 = Matrix.single i i (B i i) := by
    ext a b
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [Matrix.single_apply,ha,hb] <;> grind
  rw [h]
  simp

theorem Pin.change (h : Pin P) (hl : Vᴴ * V = 1) : Pin (V * P * Vᴴ) := by
  have ht (D : Mat I) : (V * D * Vᴴ).trace = D.trace := by
    rw [trace_mul_cycle,hl,one_mul]
  refine ⟨(ht P).trans h.mass,?_,fun B => ?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (V*P) Vᴴ,hl,mul_one,
      Matrix.mul_assoc V P,h.sq]
  have he : V * P * Vᴴ * B * (V * P * Vᴴ) = V * (P * (Vᴴ * B * V) * P) * Vᴴ := by
    simp only [Matrix.mul_assoc]
  rw [he,ht]
  conv => lhs; lhs; rhs; rw [h.collapse]
  rw [Matrix.mul_smul,Matrix.smul_mul]

def cooled (A : Mat I) (e t : ℝ) := (Real.exp (t*e):ℂ) • exp (t • A)

theorem cool_matrix [Nonempty I] (h : A.IsHermitian) :
    Tendsto (cooled (-A) (bottom h)) atTop
      (𝓝 (h.eigenvectorUnitary.val * diagonal (fun j => (populations h j:ℂ)) *
        h.eigenvectorUnitary.valᴴ)) := by
  let V := h.eigenvectorUnitary.val
  let D := diagonal (fun j => (h.eigenvalues j:ℂ))
  have hl : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hr : V * Vᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have he : A = V * D * Vᴴ := h.spectral_theorem
  have ht : Through V A D := by rw [Through,he,Matrix.mul_assoc,hl,Matrix.mul_one]
  have hd : Continuous (Matrix.diagonal : (I → ℂ) → Mat I) := by
    apply continuous_matrix
    intro i j
    by_cases hij : i = j
    · subst j; simp; fun_prop
    simp [hij]; exact continuous_const
  have hh : Tendsto (fun t : ℝ => fun j => (↑(Real.exp (t * bottom h) *
      Real.exp (-t * h.eigenvalues j)) : ℂ)) atTop (𝓝 fun j => (populations h j:ℂ)) :=
    tendsto_pi_nhds.mpr fun j => (Complex.continuous_ofReal.tendsto _).comp (cool_entry h j)
  apply (((hd.tendsto _ |>.comp hh).const_mul V).mul_const Vᴴ).congr
  intro t
  have hf := (ht.real (-t)).exp
  have hg : exp ((-t) • A) = V * exp ((-t) • D) * Vᴴ := by
    rw [← hf,Matrix.mul_assoc,hr,Matrix.mul_one]
  rw [cooled,smul_neg,← neg_smul,hg,← Matrix.smul_mul,← Matrix.mul_smul]
  simp only [Function.comp_apply,D,← diagonal_smul,exp_entries,Pi.smul_apply,Complex.real_smul,
    ← Complex.ofReal_mul,Complex.ofReal_exp]
  congr 3
  ext j
  simp

theorem at_bottom [Nonempty I] (h : A.IsHermitian) (hs : SimpleBottom h) :
    ∃ P : Mat I, Pin P ∧ Tendsto (cooled (-A) (bottom h)) atTop (𝓝 P) := by
  obtain ⟨i,hi⟩ := (lowest h).1
  refine ⟨_,?_,cool_matrix h⟩
  have he : diagonal (fun j => (populations h j:ℂ)) = Matrix.single i i (1:ℂ) := by
    have heq (j) : h.eigenvalues j = bottom h ↔ j = i :=
      ⟨fun hj => hs j i hj hi,by rintro rfl; exact hi⟩
    ext j k
    simp only [Matrix.diagonal_apply,populations,heq,Matrix.single_apply]
    split_ifs <;> simp <;> grind
  rw [he]
  exact (diagonal_pin i).change (Unitary.coe_star_mul_self h.eigenvectorUnitary)

end EdgeLimit

end Exciton
