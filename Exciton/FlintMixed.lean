module

public import Exciton.FlintHop
public import Exciton.FlintExchange

/-! Physical and auxiliary representations of the charged exchange agree on mixed regions. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton.Flint
set_option backward.isDefEq.respectTransparency false

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion Layout Defect Desk
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y : Type}

variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {U β : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {a c : T} {i : ι}
    {θ : R → ℝ} {V : ι → Mat (Fock Z)} {s : Finset T} {F I : Finset ι}
variable (D : Layout T Z U) (u : T → ℝ)

variable {δ ϕ : ι → ℝ}
variable [Fintype Y] [DecidableEq Y] (e : Y ≃ D.Config)

theorem relabel [Fintype X] [DecidableEq X] (w : X → ℝ) (p : Y ≃ X) (A : Mat X) :
    rotate (w ∘ p) (Desk.pull p A) = Desk.pull p (rotate w A) := by
  ext i j; rfl

def joint := pair (physical D u) (spin D u ∘ e)

omit [Fintype Z] [DecidableEq T] [Fintype Y] in
theorem joint_in (A : Mat (Fock Z)) : rotate (joint D u e) (innerCopy Y A) =
    innerCopy Y (rotate (physical D u) A) := by
  change rotate (pair _ _) (A ⊗ₖ (1:Mat Y)) = _ ⊗ₖ (1:Mat Y)
  rw [crossed,one]

omit [Fintype Z] [DecidableEq T] [Fintype Y] [DecidableEq Y] in
theorem joint_out (B : Mat Y) : rotate (joint D u e) (outerCopy (Fock Z) B) =
    outerCopy (Fock Z) (rotate (spin D u ∘ e) B) := by
  change rotate (pair _ _) ((1:Mat (Fock Z)) ⊗ₖ B) = (1:Mat (Fock Z)) ⊗ₖ _
  rw [crossed,one]

theorem mixed_step (s : Finset T) (a : T) (i j : D.Spin a) :
    rotate (joint D u e) (D.mixedUnit e s a i j) =
      Virtual.phase (2*u a*((j.val:ℝ)-i.val)) • D.mixedUnit e s a i j := by
  rw [mixedUnit]; split
  · change rotate _ (innerCopy Y _) = _ • innerCopy Y _
    rw [joint_in,transition,map_smul]
  change rotate _ (outerCopy (Fock Z) _) = _ • outerCopy (Fock Z) _
  rw [joint_out,relabel,change,map_smul,map_smul]

omit [Fintype T] [Fintype ι] [Fintype Z] in
theorem sum_rotation [Fintype X] (v : X → ℝ) (A : ∀ a, D.Spin a → D.Spin a → Mat X)
    (hh : ∀ a i j, rotate v (A a i j) =
      Virtual.phase (2*u a*((j.val:ℝ)-i.val)) • A a i j)
    (hϕ : ϕ i = u (G.l i) - u (G.r i)) (g : Net Z R) (α : R → ι) (δ : ι → ℝ) :
    rotate v (∑ x, ∑ y, D.spinMatrix G g α i (δ i) (ϕ i) x y •
      (A (G.l i) x.1 y.1 * A (G.r i) x.2 y.2)) =
    ∑ x, ∑ y, D.spinMatrix G g α i (δ i) 0 x y •
      (A (G.l i) x.1 y.1 * A (G.r i) x.2 y.2) := by
  simp only [map_sum,map_smul,times,hh,Matrix.smul_mul,Matrix.mul_smul,smul_smul,compose,hϕ]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [spinMatrix,add_comm (2*u (G.r i)*_),law_step]
  rfl

omit [Fintype ι] in
theorem shifted_bond (s : Finset T) (hϕ : ϕ i = u (G.l i) - u (G.r i))
    (g : Net Z R) (α : R → ι) (δ : ι → ℝ) :
    rotate (joint D u e) (D.mixedBond e s G g α δ ϕ i) = D.mixedBond e s G g α δ 0 i :=
  sum_rotation D u (joint D u e) (D.mixedUnit e s) (mixed_step D u e s) hϕ g α δ

end Exciton.Flint
