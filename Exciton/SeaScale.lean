module

public import Exciton.SeaDifference

/-! A scaled projection produces a linear penalty for the difference of the two occupations. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}


theorem diff_slope (ha : 0 ≤ A) (hl : A ≤ a • (1:Mat I)) (hs : A*A = a • A)
    (hn : a = 0 ∨ |b| ≤ a) : b • diff A ≤ diff A * diff A := by
  by_cases h : a = 0
  · rw [h,zero_smul] at hl
    rw [le_antisymm hl ha,diff,channel_zero_l,channel_zero_r,sub_self,smul_zero,Matrix.zero_mul]
  have hb := hn.resolve_left h
  have hp := lt_of_le_of_ne ((abs_nonneg _).trans hb) (Ne.symm h)
  have ht := sub_nonneg.mpr hl
  have hc := add_nonneg
    (smul_nonneg (sub_nonneg.mpr ((le_abs_self b).trans hb)) (channel_ge ha ht))
    (smul_nonneg (show 0 ≤ a+b from by linarith [(abs_le.mp hb).1]) (channel_ge ht ha))
  rw [channel_sub_r,channel_sub_l,channel_real_l,channel_real_r] at hc
  have he := smul_nonneg (inv_nonneg.mpr hp.le) hc
  apply sub_nonneg.mp
  suffices a • (diff A * diff A - b • diff A) =
      (a - b) • (a • channel A (1:Mat I) - channel A A) +
      (a + b) • (a • channel (1:Mat I) A - channel A A) by
    rwa [← this,inv_smul_smul₀ h] at he
  rw [diff_square,hs,lift_real,liftField,diff]
  module

theorem diff_cap (ha : 0 ≤ A) (hl : A ≤ a • (1:Mat I)) (hs : A*A = a • A) :
    diff A * diff A ≤ a^2 • (1:Mat (I × I)) := by
  apply sub_nonneg.mp
  have ht := sub_nonneg.mpr hl
  have hc := add_nonneg (channel_ge ht ht) (channel_ge ha ha)
  simp only [channel_sub_r,channel_sub_l,channel_real_l,channel_real_r,channel_one] at hc
  rw [diff_square,hs,lift_real,liftField]
  convert hc using 1
  module

end Fermi

end Exciton
