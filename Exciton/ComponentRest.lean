module

public import Exciton.ProductRest
public import Exciton.VirtualSign

/-! The stationary matrices and probes come from the canonical bilayer Hamiltonians on both components. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
  {m n : ℕ} {U : ℝ} {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
  {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}


def probe (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) (x : X) := O m x x

def part (g : Net X E) (m : ℕ) (U : ℝ) :=
  -drift g m U 0 - (groundEnergy g m U 0 0 / 2) • (1 : Mat (Fixed X m))

theorem rests (hg : Proper g) (hm : UnitState g U M) :
    Rest (part g m U) (probe X m) U M := by
  refine ⟨by simp [part,IsHermitian],fun x => by simp [probe,IsHermitian],hm.positive,?_⟩
  have he := (ground_iff (generator_eq hg m U 0 0)).mp hm.first
  rw [loss_apply,part,conjTranspose_sub,conjTranspose_neg,conjTranspose_smul,star_trivial,
    conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  unfold act at he
  unfold probe
  rw [show U • (∑ x, O m x x * M * (O m x x)ᴴ) =
    (-groundEnergy g m U 0 0) • M - (drift g m U 0*M + M*(drift g m U 0)ᴴ) by
      exact eq_sub_of_add_eq' he]
  module

abbrev Duo (X Y : Type) [Fintype X] [Fintype Y] (i j : ℕ) :=
  Fixed X i × Fixed Y j

def pairPart (g : Net X E) (f : Net Y R) (m n : ℕ) (U : ℝ) :=
  tandem (part g m U) (part f n U)

def pairProbe (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (m n : ℕ) := together (probe X m) (probe Y n)

theorem pair_rest (hg : Proper g) (hf : Proper f) (hm : UnitState g U M)
    (hp : UnitState f U P) :
    Rest (pairPart g f m n U) (pairProbe X Y m n) U (M ⊗ₖ P) :=
  (rests hg hm).tensor (rests hf hp)

theorem pair_recognizes (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (m n : ℕ) :
    Distinguishes (pairProbe X Y (m+1) n) (pairProbe X Y m (n+1)) := by
  exact distinguishes_left (D := probe X (m+1)) (G := probe Y n) (D' := probe X m)
    (G' := probe Y (n+1)) (number_sum _) (number_sum _) (by simp)


end Virtual

end Exciton
