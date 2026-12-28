module

public import Exciton.PortSquare

/-! Diagonal contacts can be estimated collectively, including every interference term. -/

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


def parallel (S : Finset X) : Mat X := diagonal fun x => if x ∈ S then 1 else 0

omit [Fintype X] in
theorem diagonal_ok (L S : Finset X) : Aligned L L (parallel S) 1 := by
  refine ⟨fun x y => ?_,fun x y h => ?_,one_mul _⟩
  · by_cases h : x = y <;> by_cases hx : y ∈ S <;>
      simp [parallel,h,hx]
  by_cases he : x = y
  · simp [he]
  exfalso
  exact h (by simp [parallel,he])

theorem size_zero (hr : Minimal g L) : sizeSq (zeroBand g) = width L := by
  unfold sizeSq hsPair
  rw [(zero_cut g).adj.eq,(zero_cut g).square]
  simp only [trace,diag_apply,Complex.re_sum]
  exact hr

theorem parallel_measure (g : Net X E) (S : Finset X) :
    hsPair (restricted g g (parallel S)) (zeroBand g) = ∑ x ∈ S, weightAt g x := by
  have he : restricted g g (zeroBand g) = zeroBand g := by
    rw [restricted,(zero_cut g).square,(zero_cut g).square]
  rw [restrict_pair,he,hsPair,(zero_cut g).adj.eq]
  simp [parallel,trace,diagonal_mul,weightAt]

theorem parallel_upper (g : Net X E) (S : Finset X) :
    sizeSq (restricted g g (parallel S)) ≤ ∑ x ∈ S, weightAt g x := by
  have he : restricted g g (parallel S * zeroBand g) = restricted g g (parallel S) := by
    unfold restricted
    rw [Matrix.mul_assoc (zeroBand g),Matrix.mul_assoc (parallel S),(zero_cut g).square,
      Matrix.mul_assoc]
  rw [← he]
  apply (restrict_size _ _ _).trans
  rw [sizeSq_eq]
  simp [parallel,diagonal_mul,ite_mul,weight_row,apply_ite norm,ite_pow,sum_ite_irrel]

theorem parallel_lower (hr : Minimal g L) (hw : Lᶜ.card < L.card) (S : Finset X) :
    (∑ x ∈ S, weightAt g x)^2 / width L ≤ sizeSq (restricted g g (parallel S)) := by
  have hp := width_pos hw
  let μ := ∑ x ∈ S, weightAt g x
  have ht := sizeSq_nonneg (restricted g g (parallel S) - (μ/width L) • zeroBand g)
  rw [sizeSq_sub,size_zero hr,parallel_measure] at ht
  unfold μ at ht
  field_simp at ht ⊢
  nlinarith

end Fermi

end Exciton
