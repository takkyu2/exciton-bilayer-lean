module

public import Exciton.CellGap
public import Exciton.FinitePath

/-! Bipartiteness of the complete microscopic torus, including wraps and all strong edges. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι T : Type} [DecidableEq ι] [Fintype ι] [DecidableEq T] [Fintype T]
    {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U h t : ℝ} {m n r k l p : ℕ} (D : Layout T (Point P) U)

variable {D} {ω : ℝ}
variable {β u : ℝ} {a b i : ι} {x y : Box P N}

def checker (x : Point P) := ∏ i, (-1:ℝ)^(x i).val

omit [∀ i, NeZero (P i)] [DecidableEq ι] in
theorem checker_sq (x : Point P) : checker x * checker x = 1 := by
  unfold checker
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => by rw [← mul_pow,neg_mul_neg,mul_one,one_pow]

theorem checker_step (he : ∀ i, Even (P i)) (x : Point P) (i : ι) :
    checker (tip (x,i)) = -checker x := by
  have hg : (-1:ℝ)^(tip (x,i) i).val = -(-1:ℝ)^(x i).val := by
    rw [tip_dir,Plane.plus_one_val]
    split
    · next h =>
      have hn := (he i).neg_one_pow (α:=ℝ)
      rw [← h,pow_succ,mul_neg_one] at hn
      exact hn.symm
    rw [pow_succ,mul_neg_one]
  unfold checker
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j => (-1:ℝ)^(x j).val)
    (mem_univ i),hg,mul_neg]
  congr 2
  apply prod_congr rfl
  intro j hj
  rw [tip_ne _ (mem_erase.mp hj).1]

omit [DecidableEq T] [Fintype T] in
theorem Tiling.checkerboard (A : Tiling D t) (hN : ∀ i, 3 ≤ N i)
    (he : ∀ i, Even (P i * N i)) (h : ℝ) :
    Checked ((stack D N).assemble (loose D N) h) checker := by
  refine ⟨checker_sq, fun r => ?_⟩
  obtain ⟨hs,hd,_⟩ := A.agree hN h r
  rw [hd,hs]
  exact checker_step he _ _

theorem Tiling.as_corr (A : Tiling D t) (hN : ∀ i, 3 ≤ N i)
    (h β : ℝ) (m : ℕ) (x y : Box P N) :
    G ((stack D N).assemble (loose D N) h) m U β 0 x y =
      G (grid (repeatCell P N (weights D t h))) m U β 0 x y := by
  have he := A.as_full hN h 0 0
  change full _ _ 0 0 = _ at he
  simp only [G,Z,heat,H,he]

end Tile

end Exciton
