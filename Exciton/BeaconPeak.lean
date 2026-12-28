module

public import Exciton.BeaconModes

/-! The uniform vector gives a lower bound on a true eigenvalue of the finite correlation matrix. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]


open scoped ComplexConjugate
variable {X : Type} [Fintype X] [DecidableEq X] {C : X → X → ℂ} {c : ℝ}

theorem row_total (A : Mat X) (h : A.IsHermitian) (i : X)
    (hi : ∀ j, h.eigenvalues j ≤ h.eigenvalues i) :
    (∑ x, ∑ y, (A x y).re) ≤ h.eigenvalues i * Fintype.card X := by
  let J : Mat X := Matrix.of fun _ _ => 1
  let W := h.eigenvectorUnitary.val
  let D := diagonal (fun i => (h.eigenvalues i : ℂ))
  let R := Wᴴ * J * W
  have hr : W * Wᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have he : A = W * D * Wᴴ := h.spectral_theorem
  have hR (k : X) : 0 ≤ (R k k).re := by
    have hh : R k k = conj (∑ x, W x k) * ∑ x, W x k := by
      simp only [R, J, Matrix.mul_apply, of_apply, conjTranspose_apply, mul_one,
        map_sum, Complex.star_def, mul_sum]
    rw [hh,mul_comm,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hs : ∑ j, (R j j).re = Fintype.card X := by
    have ht : R.trace = J.trace := by
      rw [show R = Wᴴ * J * W from rfl,trace_mul_comm,← Matrix.mul_assoc,hr,Matrix.one_mul]
    have hu := congrArg Complex.re ht
    simpa [J,Matrix.trace,Matrix.diag,Complex.re_sum] using hu
  have ht : (A * J).trace = (D * R).trace := by
    rw [he,Matrix.mul_assoc _ Wᴴ,trace_mul_cycle,trace_mul_comm]
  have ha : (∑ x, ∑ y, (A x y).re) = (A * J).trace.re := by
    simp [J,Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum]
  rw [ha,ht,← hs,mul_sum,Matrix.trace,Complex.re_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [Matrix.diag,D,diagonal_mul,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right (hi j) (hR j)

theorem ModeFloor.of_sum [Nonempty X] (h : (Matrix.of C).IsHermitian)
    (hs : c * (Fintype.card X:ℝ)^2 ≤ ∑ x, ∑ y, (C x y).re) : ModeFloor C c := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ h.eigenvalues univ_nonempty
  have ht := hs.trans (row_total _ h i (fun j => hi j (mem_univ _)))
  refine ⟨hs,h.eigenvalues i,(h.eigenvectorBasis i).ofLp,?_,h.mulVec_eigenvectorBasis i,?_⟩
  · exact fun he => h.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun he j)
  rw [sq,← mul_assoc] at ht
  exact le_of_mul_le_mul_right ht (by positivity)

end Torus

end Exciton
