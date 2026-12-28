module

public import Exciton.Bundle

/-! Commutation and parity tests for arbitrary sums of contacts. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

omit [Fintype R] in
theorem comm_link (h : Commute W (bondOp (g.dst r) (g.src r)))
    (k : Commute W (bondOp (g.src r) (g.dst r))) (θ : R → ℝ) : Commute W (link g θ r) := by
  rw [link,singleLink,conjTranspose_smul,bond_adj]
  exact ((h.smul_right _).add_right (k.smul_right _)).neg_right

omit [Fintype R] in
theorem flip_link (h : Flips W (bondOp (g.dst r) (g.src r)))
    (k : Flips W (bondOp (g.src r) (g.dst r))) (θ : R → ℝ) : Flips W (link g θ r) := by
  rw [link,singleLink,conjTranspose_smul,bond_adj,Flips,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,h,k,Matrix.smul_mul,
    Matrix.smul_mul,smul_neg,smul_neg,neg_add]
  abel

omit [Fintype ι] in
theorem comm_bundle (h : ∀ r, α r = i → Commute W (bondOp (g.dst r) (g.src r)))
    (k : ∀ r, α r = i → Commute W (bondOp (g.src r) (g.dst r))) (θ : R → ℝ) :
    Commute W (bundle α g θ i) :=
  Commute.sum_right _ _ _ fun r hr =>
    comm_link (h r (mem_filter.mp hr).2) (k r (mem_filter.mp hr).2) θ

omit [Fintype ι] in
theorem flip_bundle (h : ∀ r, α r = i → Flips W (link g θ r)) :
    Flips W (bundle α g θ i) := by
  rw [Flips,bundle,Matrix.mul_sum,Matrix.sum_mul,← sum_neg_distrib]
  exact sum_congr rfl fun r hr => h r (mem_filter.mp hr).2

/-- Microscopic bonds assigned to a pair need not be consistently oriented. -/
def Routed (π : Z → T) (G : Links T ι) (g : Net Z R) (α : R → ι) :=
  ∀ r, G.ends (α r) = {π (g.dst r),π (g.src r)}

namespace Routed
variable (h : Routed π G g α)
include h
omit [Fintype ι] [Fintype T] [Fintype Z] [Fintype R] [DecidableEq ι] [DecidableEq Z] in
theorem unique (r : R) : π (g.dst r) ≠ π (g.src r) := by
  intro he
  have hh := congrArg Finset.card (h r)
  simp [Links.ends,G.proper,he] at hh

omit [Fintype ι] [Fintype T] [Fintype Z] [Fintype R] [DecidableEq ι] [DecidableEq Z] in
theorem proper : Proper g := fun r he => h.unique r (congrArg π he)

omit [Fintype ι] [Fintype T] [Fintype Z] [Fintype R] [DecidableEq ι] [DecidableEq Z] in
theorem at_ends (hr : α r = i) : π (g.dst r) ∈ G.ends i ∧ π (g.src r) ∈ G.ends i := by
  rw [← hr,h r]; simp

end Routed


end Embed

end Exciton
