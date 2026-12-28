module

public import Exciton.RidgeBound

/-! Fixed scales, nearest-neighbour stars and a separation growing faster than the integration radius. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}


def rad (n : ℕ) := 1000000000000000000^n
def gap (n : ℕ) := 10000000000 * 2^n * rad n

theorem rad_zero : rad 0 = 1 := rfl

theorem rad_succ (n : ℕ) : rad (n+1) = 1000000000000000000 * rad n := pow_succ' _ _

theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

theorem rad_mono : Monotone rad := fun _ _ h => Nat.pow_le_pow_right (by decide) h

theorem rad_far (h : m < n) : 1000000000000000000 * rad m ≤ rad n :=
  (rad_succ m).ge.trans (rad_mono h)

theorem gap_big (n : ℕ) : 10000000000 * rad n ≤ gap n := by
  unfold gap
  have he : 1 ≤ (2:ℕ)^n := Nat.one_le_pow _ _ (by decide)
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ he)

theorem gap_pos (n : ℕ) : 0 < gap n := by have := gap_big n; have := rad_pos n; omega

theorem gap_mono : Monotone gap :=
  fun _ _ h => Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
    (rad_mono h)

def Band (o : Point N) (F : ℕ → Finset (Point N)) :=
  ∀ j, ball o (rad j) ⊆ F j ∧ F j ⊆ ball o (4*rad j)

def Separated (c : I → Point N) (n : ℕ) :=
  ∀ i j, i ≠ j → gap n ≤ distance (c i) (c j)

def Clear (c : I → Point N) (n : ℕ) (Y₀ : Set (Point N)) :=
  ∀ i, ∀ y ∈ Y₀, gap n ≤ distance (c i) y

def Blocks (c : I → Point N) (r : ℕ) : Finset (Point N) :=
  univ.biUnion fun i => ball (c i) r

theorem blocks_mem : x ∈ Blocks c r ↔ ∃ i, distance (c i) x ≤ r := by
  simp only [Blocks,mem_biUnion,mem_ball,mem_univ,true_and]

theorem blocks_inc (c : I → Point N) (h : r ≤ s) : Blocks c r ⊆ Blocks c s :=
  fun _ hx => blocks_mem.mpr ((blocks_mem.mp hx).imp fun _ hi => hi.trans h)

theorem one_block (c : I → Point N) (r : ℕ) (i : I) : ball (c i) r ⊆ Blocks c r :=
  fun _ hx => blocks_mem.mpr ⟨i,mem_ball.mp hx⟩

end Exciton.Boreas
