module

public import Exciton.Vectorize

/-! Positive and negative spectral parts and nonnegative Hilbert-Schmidt pairing. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}

theorem split_sign (h : C.IsHermitian) :
    ∃ A B : Mat I, A.PosSemidef ∧ B.PosSemidef ∧ A*B = 0 ∧ C = A-B := by
  let W := h.eigenvectorUnitary.val
  let p := fun i => ((max (h.eigenvalues i) 0:ℝ):ℂ)
  let q := fun i => ((max (-h.eigenvalues i) 0:ℝ):ℂ)
  have he : C = W * diagonal (fun i => (h.eigenvalues i:ℂ)) * Wᴴ := h.spectral_theorem
  have ht : Wᴴ * W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hp : (diagonal p).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => by simp [p,Complex.nonneg_iff])
  have hq : (diagonal q).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => by simp [q,Complex.nonneg_iff])
  refine ⟨_,_,hp.mul_mul_conjTranspose_same W,hq.mul_mul_conjTranspose_same W,?_,?_⟩
  · have hs : (fun i => p i * q i) = fun _ => 0 := by
      funext i
      rcases le_total (h.eigenvalues i) 0 with hi|hi
      · simp [p,max_eq_right hi]
      simp [q,max_eq_right (neg_nonpos.mpr hi)]
    rw [Matrix.mul_assoc,Matrix.mul_assoc W (diagonal p),
      ← Matrix.mul_assoc Wᴴ,← Matrix.mul_assoc Wᴴ,ht,one_mul,
      ← Matrix.mul_assoc (diagonal p),diagonal_mul_diagonal,hs,diagonal_zero,zero_mul,mul_zero]
  have hs : (fun i => p i - q i) = fun i => (h.eigenvalues i:ℂ) := by
    funext i
    rcases le_total (h.eigenvalues i) 0 with hi|hi
    · simp [p,q,max_eq_right hi,max_eq_left (neg_nonneg.mpr hi)]
    simp [p,q,max_eq_left hi,max_eq_right (neg_nonpos.mpr hi)]
  rw [← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub,hs,← he]

theorem positive_trace (h : A.PosSemidef) (k : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  let W := h.isHermitian.eigenvectorUnitary.val
  let d := fun i => (h.isHermitian.eigenvalues i:ℂ)
  have he : A = W * diagonal d * Wᴴ := h.isHermitian.spectral_theorem

  have hp := k.conjTranspose_mul_mul_same W
  have ht : (W * diagonal d * Wᴴ * B).trace = (diagonal d * (Wᴴ * B * W)).trace := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [he,ht,trace]
  refine sum_nonneg (fun i _ => ?_)
  rw [diag_apply,diagonal_mul]
  exact mul_nonneg (by simpa [d,Complex.nonneg_iff] using h.eigenvalues_nonneg i) hp.diag_nonneg

end Magnet

end Exciton
