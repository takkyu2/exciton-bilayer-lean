module

public import Exciton.CellBypass

/-! Uniform detour for distinct mobile sites at bounded physical distance. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Spread
variable {ι : Type} [DecidableEq ι] {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {a b i : ι} {x y : Box P N} {z : Point P}

variable {n : ℕ}

theorem road_lift (hab : b ≠ a) (hp : ∀ i, 4 ≤ P i)
    (h : Walk (grid (0 : Bond P N → ℝ)) n x y) :
    Walk (road P N (freeSite a)) (6*n) (detour P N b x) (detour P N b y) := by
  induction h with
  | stay => exact .stay ..
  | @step n x z u he h ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    suffices Walk (road P N (freeSite a)) 6 (detour P N b x) (detour P N b z) from this.join ih
    obtain ⟨⟨s,i⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := he
    · exact road_step hab hp s i
    exact (road_step hab hp s i).rev

theorem road_in (hab : b ≠ a) (hp : ∀ i, 4 ≤ P i) (hx : freeSite a (within P N x)) :
    Walk (road P N (freeSite a)) 1 x (detour P N b x) := by
  unfold detour
  split
  · next he => exact road_one hx (off_row hab (row_start (hp b) he))
  exact .stay ..

variable [Fintype ι]

theorem road_path (hab : b ≠ a) (hp : ∀ i, 4 ≤ P i)
    (hx : freeSite a (within P N x)) (hy : freeSite a (within P N y))
    (h : distance x y ≤ n) : Walk (road P N (freeSite a)) (1+6*n+1) x y :=
  ((road_in hab hp hx).join (road_lift hab hp ((shortest 0 x y).mono h))).join
    (road_in hab hp hy).rev

end Tile

end Exciton
