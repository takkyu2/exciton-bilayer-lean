module

public import Exciton.TreeWitness

/-! Testing a single physical port and the inner product of two projected diagonal ports. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


omit [DecidableEq X] [DecidableEq Y] in
theorem sizeSq_add (A B : Matrix X Y ℂ) :
    sizeSq (A+B) = sizeSq A + sizeSq B + 2 * hsPair A B := by
  have he := hs_symm B A
  unfold sizeSq hsPair at *
  simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,trace_add,Complex.add_re]
  linarith

omit [DecidableEq X] [DecidableEq Y] in
theorem add_le (A B : Matrix X Y ℂ) : sizeSq (A+B) ≤ 2*(sizeSq A + sizeSq B) := by
  have ht := sizeSq_nonneg (A - (1:ℝ) • B)
  rw [sizeSq_sub] at ht
  rw [sizeSq_add]
  linarith

theorem one_project (g : Net X E) (f : Net Y R) (x i : X) (y j : Y) :
    restricted g f (Matrix.single x y 1) i j = zeroBand g i x * zeroBand f y j := by
  simp [restricted,Matrix.mul_apply,Matrix.single_apply,ite_and]

theorem one_size (g : Net X E) (f : Net Y R) (x : X) (y : Y) :
    sizeSq (restricted g f (Matrix.single x y 1)) = weightAt g x * weightAt f y := by
  simp only [sizeSq_eq,one_project,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  rw [weight_row f,← zero_score g x]
  rfl

theorem cross_pair (g : Net X E) (x y : X) :
    hsPair (restricted g g (Matrix.single x x 1)) (restricted g g (Matrix.single y y 1)) =
      ‖zeroBand g y x‖^2 := by
  rw [show hsPair (restricted g g (Matrix.single x x 1)) (restricted g g (Matrix.single y y 1))
      = hsPair (restricted g g (Matrix.single x x 1)) (Matrix.single y y 1) by
    rw [← restrict_pair,restrict_twice]]
  have he : zeroBand g x y = star (zeroBand g y x) :=
    (congrArg (fun M => M x y) (zero_cut g).adj.eq).symm
  simp [hsPair,trace,Matrix.mul_apply,one_project,Matrix.single_apply,ite_and,he,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

omit [Fintype X] in
theorem aligned_single (hx : x ∈ L) (hy : y ∈ L) :
    Aligned L L (Matrix.single x y 1) 1 := by
  refine ⟨fun i j => ?_,fun i j h => ?_,one_mul _⟩
  · simp only [Matrix.single_apply]
    split <;> simp
  simp only [Matrix.single_apply,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at h
  obtain ⟨rfl,rfl⟩ := h
  simp [color,hx,hy]

end Fermi

end Exciton
