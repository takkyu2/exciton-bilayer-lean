module

public import Exciton.ReservoirFlip

/-! The exact two-tree spectrum and its spin reversal, including every descendant. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

open Coupled
variable {v g : ℝ}

abbrev Level (n : ℕ) := Σ j : Fin (n+1), Fin (2*j.val+1)
def state (i : Level n) := (i.1.val:ℝ) - i.2.val
def cost (i : Level n) := (i.1.val:ℝ)*(i.1.val+1:ℝ)

def tower (n : ℕ) (g : ℝ) : Data where
  X := Level n
  point := state
  logWeight i := -g * cost i

def reverse (n : ℕ) : Equiv.Perm (Level n) where
  toFun i := ⟨i.1,i.2.rev⟩
  invFun i := ⟨i.1,i.2.rev⟩
  left_inv i := by simp
  right_inv i := by simp

theorem reverse_state (i : Level n) : state (reverse n i) = -state i := by
  have he : (i.2.rev.val:ℝ) + i.2.val = 2*(i.1.val:ℝ) := by
    exact_mod_cast (show i.2.rev.val + i.2.val = 2*i.1.val by rw [Fin.val_rev]; omega)
  change (i.1.val:ℝ) - i.2.rev.val = -((i.1.val:ℝ)-i.2.val)
  linarith

theorem tower_balanced (n : ℕ) (g : ℝ) : (tower n g).Balanced :=
  balanced_of _ (reverse n) reverse_state (fun _ => rfl)

theorem tower_bound (n : ℕ) (g : ℝ) : (tower n g).Bounded n := by
  intro i
  change |state (n:=n) i| ≤ _
  cases i with
  | mk j p =>
    have he : (j.val:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    have hp : (p.val:ℝ) ≤ 2*j.val := by exact_mod_cast (Nat.le_of_lt_succ p.isLt)
    simp only [state,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) p.val]

theorem tower_sum (n : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ i : Level n, f i.1.val i.2.val) =
    ∑ j ∈ range (n+1), ∑ p ∈ range (2*j+1), f j p := by
  rw [Fintype.sum_sigma]
  simp only [Fin.sum_univ_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun j => ∑ p ∈ range (2*j+1), f j p) (n+1)

end Reservoir

end Exciton
