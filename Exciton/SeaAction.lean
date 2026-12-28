module

public import Exciton.SeaSlice
public import Exciton.SeaHopping

/-! Each strictly negative creator and each strictly positive annihilator vanish on the free ground space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit Spread
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}


def occupied (g : Net X E) := sea (kinetic_adj g)

theorem occupied_cut (g : Net X E) : Cut (occupied g) := sea_cut _

theorem slice_move (g : Net X E) (x i : X) :
    bracket (kinetic g) (mode x (slice (hopping_adj g) i)) =
    (hopping_adj g).eigenvalues i • mode x (slice (hopping_adj g) i) := by
  rw [kinetic_mode,slice_left,mode_smul]

theorem negative_block (g : Net X E) (x : X) (f : ℝ → ℝ) (hf : ∀ r, 0 ≤ r → f r = 0) :
    mode x (pick (hopping_adj g) f) * occupied g = 0 := by
  rw [pick,map_sum,Finset.sum_mul]
  refine sum_eq_zero fun i _ => ?_
  rw [mode_smul,Matrix.smul_mul]
  rcases lt_or_ge ((hopping_adj g).eigenvalues i) 0 with h|h
  · rw [occupied,lower_sea (kinetic_adj g) (slice_move g x i) h,smul_zero]
  rw [hf _ h,zero_smul]

theorem positive_block (g : Net X E) (x : X) (f : ℝ → ℝ) (hf : ∀ r, r ≤ 0 → f r = 0) :
    (mode x (pick (hopping_adj g) f))ᴴ * occupied g = 0 := by
  rw [pick,map_sum,conjTranspose_sum,Finset.sum_mul]
  refine sum_eq_zero fun i _ => ?_
  rw [mode_smul,conjTranspose_smul,star_trivial,Matrix.smul_mul]
  rcases lt_or_ge 0 ((hopping_adj g).eigenvalues i) with h|h
  · rw [occupied,raise_sea (kinetic_adj g) (slice_move g x i) h,smul_zero]
  rw [hf _ h,zero_smul]

end Fermi

end Exciton
