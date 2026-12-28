module

public import Exciton.WeaveLift

/-! Only the marked registers retain a joint evolution in a fixed clock history. -/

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

variable [∀ i, Nonempty (X i)] [DecidableEq T]
    {E : Type} {l : List E} {u : E → ℝ} {A : E → ∀ i, Mat (X i)}

theorem separate (hh : Tied j s X B H) (hj : Tied j s X B J)
    (V W : ∀ i, Mat (X i)) (l : List E) (u : E → ℝ) (A : E → ∀ i, Mat (X i)) :
    meanTrace (J * outerCopy (Fock Z) (slice Bᶜ W) *
      Passage.chain l u (fun a => outerCopy (Fock Z) (tensor (A a)))
        (H + outerCopy (Fock Z) (sumLocal V))) =
    meanTrace (J * Passage.chain l u (fun a => outerCopy (Fock Z) (slice B (A a)))
      (H + outerCopy (Fock Z) (onsite B V))) *
      ∏ i ∈ Bᶜ, meanTrace (W i * Passage.chain l u (fun a => A a i) (V i)) := by
  have he (a) : outerCopy (Fock Z) (tensor (A a)) =
      outerCopy (Fock Z) (slice B (A a)) * outerCopy (Fock Z) (slice Bᶜ (A a)) := by
    rw [full_slice B,spin_mul]
  rw [full_onsite B,map_add,← add_assoc]
  simp only [he]
  rw [Tied.separate (l:=l) (disjoint_empty_right s) disjoint_compl_right
    (hh.add (onsite_based B V)) (onsite_based Bᶜ V) hj (slice_based Bᶜ W)
    (fun a _ => slice_based B (A a)) (fun a _ => slice_based Bᶜ (A a)) u,
    slice_chain,← spin_mul,mean_spin,← slice_mul,slice_mean]

def volume (X : I → Type) [∀ i, Fintype (X i)] (B : Finset I) : ℂ :=
  ∏ i ∈ B, (Fintype.card (X i):ℂ)

omit [∀ i, DecidableEq (X i)] in
theorem half_trace (V : ∀ i, Mat (X i)) (B : Finset I) :
    (Fintype.card (Word X):ℂ) * (∏ i ∈ Bᶜ, meanTrace (V i)) =
      volume X B * ∏ i ∈ Bᶜ, (V i).trace := by
  rw [show Fintype.card (Word X) = ∏ i, Fintype.card (X i) from Fintype.card_pi,
    Nat.cast_prod,← prod_mul_prod_compl B,volume,mul_assoc,← Finset.prod_mul_distrib]
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  rw [meanTrace,mul_div_cancel₀ _ (by positivity)]

omit [DecidableEq Z] [∀ i, DecidableEq (X i)] in
theorem joint_mean (J : Mat (Fock Z × Word X)) :
    J.trace / Fintype.card (Fock Z) =
      (Fintype.card (Word X):ℂ) * meanTrace J := by
  rw [meanTrace,show Fintype.card (Fock Z × Word X) = Fintype.card (Fock Z)*Fintype.card (Word X)
    from Fintype.card_prod _ _,Nat.cast_mul,← div_div,
    mul_div_cancel₀ _ (by positivity)]

end Partitioned

end Embed.Layout

end Exciton
