module

public import Exciton.WeaveLift

/-! Norm costs of ordinary generators and spin insertions are paid only on their active registers. -/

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

def starInsert (X : I → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (i : I) :
    Mat (X i) →⋆ₐ[ℂ] Mat (Word X) where
  toAlgHom := Desk.inclusion X i
  map_star' M := by
    change tensor (localize X i Mᴴ) = (tensor (localize X i M))ᴴ
    rw [tensor_adj]
    apply congrArg tensor
    funext j
    by_cases h : j = i
    · subst j; simp [localize]
    simp [localize,h]

theorem insert_norm (i : I) (M : Mat (X i)) :
    ‖Desk.insertAt X i M‖ ≤ ‖M‖ := NonUnitalStarAlgHom.norm_apply_le (starInsert X i) M

theorem onsite_norm (B : Finset I) (V : ∀ i, Mat (X i)) :
    ‖onsite B V‖ ≤ ∑ i ∈ B, ‖V i‖ :=
  (norm_sum_le ..).trans (sum_le_sum fun i _ => insert_norm i (V i))

omit [∀ i, Fintype (X i)] in
theorem slice_single (i : I) (V : ∀ i, Mat (X i)) :
    slice {i} V = Desk.insertAt X i (V i) := by
  unfold slice Desk.insertAt
  apply congrArg tensor
  funext j
  by_cases h : j=i
  · subst j; simp [localize]
  simp [localize,h]

theorem slice_norm [∀ i, Nonempty (X i)] (B : Finset I) (V : ∀ i, Mat (X i)) :
    ‖slice B V‖ ≤ ∏ i ∈ B, ‖V i‖ := by
  induction B using Finset.induction_on with
  | empty => simp [slice,tensor_one]
  | @insert i B hi ih =>
    rw [prod_insert hi,← singleton_union, slice_union (disjoint_singleton_left.mpr hi),slice_single]
    exact (norm_mul_le ..).trans (mul_le_mul (insert_norm i _) ih (norm_nonneg _) (norm_nonneg _))

end Partitioned

end Embed.Layout

end Exciton
