module

public import Exciton.WeaveExpansion

/-! Disintegrate each clock history before summing over the contact differences. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Desk Filter Topology
open scoped Kronecker
variable {T Z I : Type} [Fintype Z] [DecidableEq Z]
    [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {j : Z → T} {s r : Finset T} {B C : Finset I} {M N : Mat (Fock Z)}
    {V W : (i : I) → Mat (X i)}
    {H K J L : Mat (Fock Z × Word X)}

namespace Partitioned
open Clockwork Coupled
variable {E : Type} [Fintype E] [DecidableEq E] {l : List E} {n : ℕ}
    {D : ∀ i, Mat (X i)} {A : E → ∀ i, Mat (X i)}

variable [∀ i, Nonempty (X i)] [DecidableEq T]

def traceOutside (B : Finset I) (D W : ∀ i, Mat (X i)) (A : E → ∀ i, Mat (X i))
    (l : List E) (S : Finset (Beats E n)) :=
  ∏ i ∈ Bᶜ, (W i * programAt D A l S i).trace

def traceInside (B : Finset I) (H J : Mat (Fock Z × Word X))
    (D : ∀ i, Mat (X i)) (A : E → ∀ i, Mat (X i))
    (l : List E) (S : Finset (Beats E n)) :=
  meanTrace (J * Passage.chain (rounds l n) (fun _ => stride E n)
    (fun p => outerCopy (Fock Z) (slice B (selected A S p))) (H + outerCopy (Fock Z) (onsite B D)))

theorem rotation_local (hh : Tied j s X B H) (hj : Tied j s X B J)
    (D W : ∀ i, Mat (X i)) (A : E → ∀ i, Mat (X i))
    (c : E → ℂ) (hl : Whole l) (n : ℕ) :
    rotationTrace (H + outerCopy (Fock Z) (sumLocal D))
      (J * outerCopy (Fock Z) (slice Bᶜ W)) A c l n =
    ∑ S : Finset (Beats E n), Clockwork.bill c S * (traceInside B H J D A l S *
      (volume X B * traceOutside B D W A l S)) := by
  rw [rotate_expand _ _ _ _ hl]
  refine sum_congr rfl fun S _ => ?_
  rw [joint_mean,separate hh hj,mul_left_comm (Fintype.card (Word X):ℂ),half_trace]
  rfl

omit [∀ i, Nonempty (X i)] in
theorem cross_legs (M : Mat (Fock Z)) (W : Mat (Word X)) :
    Commute (outerCopy (Fock Z) W) (innerCopy (Word X) M) := by
  change ((1:Mat (Fock Z)) ⊗ₖ W) * (M ⊗ₖ (1:Mat (Word X))) = (M ⊗ₖ (1:Mat (Word X))) * ((1:Mat (Fock Z)) ⊗ₖ W)
  rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,
    Matrix.one_mul]

end Partitioned

end Embed.Layout

end Exciton
