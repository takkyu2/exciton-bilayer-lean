module

public import Exciton.WeaveChain

/-! Restriction to a set of spin registers and its dimension-normalized trace. -/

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

def slice (B : Finset I) (V : ∀ i, Mat (X i)) :=
  tensor (fun i => if i ∈ B then V i else 1)

def onsite (B : Finset I) (V : ∀ i, Mat (X i)) :=
  ∑ i ∈ B, Desk.insertAt X i (V i)

theorem slice_based (B : Finset I) (V : ∀ i, Mat (X i)) :
    Tied j s X B (outerCopy (Fock Z) (slice B V)) :=
  .outside (show idleOff B (fun i => if i ∈ B then V i else 1) from
    fun _ hi => ite_eq_right hi)

theorem onsite_based (B : Finset I) (V : ∀ i, Mat (X i)) :
    Tied j s X B (outerCopy (Fock Z) (onsite B V)) := by
  rw [onsite,map_sum]
  exact .sum _ fun i hi => .single hi _

theorem slice_one (B : Finset I) : slice B (fun i => (1:Mat (X i))) = 1 := by
  simp [slice,tensor_one]

theorem slice_mul (B : Finset I) (V W : ∀ i, Mat (X i)) :
    slice B (fun i => V i * W i) = slice B V * slice B W := by
  unfold slice
  rw [tensor_mul]
  apply congrArg tensor
  funext i
  split <;> simp

theorem slice_union (hd : Disjoint B C) (V : ∀ i, Mat (X i)) :
    slice (B ∪ C) V = slice B V * slice C V := by
  unfold slice
  rw [tensor_mul]
  apply congrArg tensor
  funext i
  by_cases hi : i ∈ B
  · simp [hi,disjoint_left.mp hd hi]
  simp [hi]

theorem full_slice (B : Finset I) (V : ∀ i, Mat (X i)) :
    tensor V = slice B V * slice Bᶜ V := by
  rw [← slice_union disjoint_compl_right]
  simp [slice]

omit [∀ i, Fintype (X i)] in
theorem full_onsite (B : Finset I) (V : ∀ i, Mat (X i)) :
    sumLocal V = onsite B V + onsite Bᶜ V := (sum_add_sum_compl ..).symm

theorem slice_mean [∀ i, Nonempty (X i)] (B : Finset I) (V : ∀ i, Mat (X i)) :
    meanTrace (slice B V) = ∏ i ∈ B, meanTrace (V i) := by
  rw [slice,tensor_mean]
  simp only [apply_ite meanTrace,mean_one,← prod_filter]
  simp

theorem onsite_heat (B : Finset I) (V : ∀ i, Mat (X i)) (w : ℝ) :
    exp (w • onsite B V) = slice B (fun i => exp (w • V i)) := by
  have ht : w • onsite B V = onsite B (fun i => w • V i) := by
    unfold onsite
    rw [Finset.smul_sum]
    exact sum_congr rfl fun i _ => ((Desk.inclusion X i).toLinearMap.map_smul_of_tower w (V i)).symm
  rw [ht,onsite,exp_some]
  rfl

end Partitioned

end Embed.Layout

end Exciton
