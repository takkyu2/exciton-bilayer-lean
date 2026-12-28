module

public import Exciton.SeaBand
public import Exciton.SeaHopping

/-! On an alternating graph the negative and positive local spectral weights coincide. -/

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


def zeroBand (g : Net X E) := nullProj (hopping_adj g)
def weightAt (g : Net X E) (x : X) := (zeroBand g x x).re
def pedestal (g : Net X E) (x : X) := (1 - weightAt g x) / 2

theorem zero_cut (g : Net X E) : Cut (zeroBand g) := null_cut _

theorem weight_ge (g : Net X E) (x : X) : 0 ≤ weightAt g x :=
  (Complex.nonneg_iff.mp (show 0 ≤ zeroBand g x x from
    (Matrix.nonneg_iff_posSemidef.mp (zero_cut g).ge).diag_nonneg)).1

theorem weight_le (g : Net X E) (x : X) : weightAt g x ≤ 1 := by
  have ht := (Complex.nonneg_iff.mp (show 0 ≤ (1-zeroBand g) x x from
    (Matrix.nonneg_iff_posSemidef.mp (zero_cut g).flip.ge).diag_nonneg)).1
  simpa [weightAt,sub_nonneg] using ht

theorem weight_entry (g : Net X E) (x : X) : zeroBand g x x = (weightAt g x : ℂ) := by
  have ht := (Complex.nonneg_iff.mp (show 0 ≤ zeroBand g x x from
    (Matrix.nonneg_iff_posSemidef.mp (zero_cut g).ge).diag_nonneg)).2
  apply Complex.ext <;> simp [weightAt,ht]

theorem chiral (hs : Alternating g L) :
    hopping g * diagonal (color L) = -(diagonal (color L) * hopping g) := by
  let D := diagonal (color L)
  have he (i j : X) (h : color L i = -color L j) :
      step i j * D = -(D * step i j) := by
    ext r s
    rw [Matrix.neg_apply,mul_diagonal,diagonal_mul,step,Matrix.single_apply]
    split
    · next hh =>
      obtain ⟨rfl,rfl⟩ := hh
      simp [h]
    simp
  unfold hopping
  rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg,Finset.sum_mul,Finset.mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,he _ _ (hs i),
    he _ _ (by rw [hs i,neg_neg]),← neg_add,smul_neg,neg_neg]

theorem filled_entry (hs : Alternating g L) (x : X) :
    filled (hopping_adj g) x x = (pedestal g x : ℂ) := by
  have he := congrArg (fun B => B x x) (opposite_bands (hopping_adj g) (chiral hs))
  simp only [mul_diagonal,diagonal_mul] at he
  rw [mul_comm (color L x)] at he
  have hn : color L x ≠ 0 := by unfold color; split <;> norm_num
  have ht := congrArg (fun B => B x x) (three_bands (hopping_adj g))
  have hw : nullProj (hopping_adj g) x x = (weightAt g x : ℂ) := weight_entry g x
  simp only [Matrix.add_apply,Matrix.one_apply_eq,hw,
    ← mul_right_cancel₀ hn he] at ht
  unfold pedestal
  push_cast
  linear_combination ht / 2

end Fermi

end Exciton
