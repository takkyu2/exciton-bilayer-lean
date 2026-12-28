module

public import Exciton.DeskSource

/-! Real diagonal charge filters against a conserved heat kernel and a Hermitian reader. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open Cold Embed
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {a b i j : I}
    {A B : (i : I) → Mat (X i)}

open Coupled
variable {m : ℕ}
open Magnet Glide
variable {n : ℕ} {f : I → ℝ} {H K : Mat I} {q R x : ℝ} {z : ℂ}

theorem filter_real (h : Conserves f H) (ha : H.IsHermitian) (hk : K.IsHermitian)
    (u : ℝ → ℝ) :
    (∑ i, (u (f i):ℂ) * (K * exp H) i i).im = 0 := by
  let D : Mat I := diagonal fun i => (u (f i):ℂ)
  have hc : Commute D H := by
    change D * H = H * D
    ext i j
    rw [show D = _ from rfl,diagonal_mul,mul_diagonal]
    by_cases hi : H i j = 0
    · simp [hi]
    rw [h i j hi,mul_comm]
  have hd : Dᴴ = D := by simp [D]
  have ht : (D * (K * exp H)).trace = ∑ i, (u (f i):ℂ) * (K * exp H) i i := by
    simp [D,trace]
  rw [← ht,← Complex.conj_eq_iff_im,← Complex.star_def,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_mul,ha.exp.eq,hk.eq,hd,Matrix.mul_assoc,trace_mul_comm,
    Matrix.mul_assoc,hc.exp_right.eq,← Matrix.mul_assoc,trace_mul_comm]

theorem reading_real (h : Conserves f H) (ha : H.IsHermitian) (hk : K.IsHermitian)
    (q R x : ℝ) :
    (reading f q R (K * exp H) x).im = 0 := by
  simpa [reading,Complex.ofReal_exp] using filter_real h ha hk
    (fun e => Real.exp ((e-q)*(x/R)))

theorem fixed_real (h : Conserves f H) (ha : H.IsHermitian) (hk : K.IsHermitian)
    (q : ℝ) :
    (fixedTrace f q (K * exp H)).im = 0 := by
  simpa [fixedTrace,Finset.sum_filter,ite_mul,apply_ite Complex.im] using filter_real h ha hk
    (fun e => if e=q then 1 else 0)

end Desk

end Exciton
