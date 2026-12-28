module

public import Exciton.SeaSectors

/-! Absorb a scalar loss using the integer spacings between distinct layer charges. -/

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

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}


variable {ε : ℝ}

theorem sector_gap (h : m ≠ k) : (1:ℝ) ≤ |(m:ℝ)-k| := by
  rcases lt_or_gt_of_ne h with hh|hh
  · have ht : (m:ℝ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hh)
    linarith [neg_le_abs ((m:ℝ)-k)]
  have ht : (k:ℝ)+1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hh)
  linarith [le_abs_self ((m:ℝ)-k)]

theorem charge_round (hc : Conserves counts H) (hp : 0 ≤ H) (he : 0 ≤ ε) (ha : 0 ≤ a)
    (hm : ∀ b : ℝ, |b| ≤ a → (U*b) • bias X - ε • (1 : Mat (Fock X)) ≤ H) :
    (U*a-ε) • imbalance X ≤ H := by
  have hl (m k : ℕ) : (U*a-ε) • (|(m:ℝ)-k| • sectionAt X m k) ≤
      sectionAt X m k * H * sectionAt X m k := by
    have hs := section_cut X m k
    by_cases hh : m = k
    · rw [hh,sub_self,abs_zero,zero_smul,smul_zero]
      simpa only [Matrix.mul_zero,Matrix.zero_mul,hh] using cut_mono hs hp
    let w : ℝ := if k ≤ m then a else -a
    have hw : |w| ≤ a := by unfold w; split <;> simp [abs_of_nonneg ha]
    have hd : w * ((m:ℝ)-k) = a * |(m:ℝ)-k| := by
      unfold w
      split
      · next hn => rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hn))]
      next hn =>
        rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (not_le.mp hn).le)),neg_mul,mul_neg]
    have ht := cut_mono hs (hm w hw)
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.smul_mul,hs.square,Matrix.mul_assoc,bias_total,
      Matrix.mul_smul,hs.square,smul_smul,← sub_smul,mul_assoc,hd] at ht
    apply le_trans _ ht
    rw [smul_smul]
    exact smul_le_smul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left (sector_gap hh) he]) hs.ge
  conv_rhs => rw [← sum_compress hc]
  rw [imbalance,Finset.smul_sum]
  exact sum_le_sum fun i _ => by rw [Finset.smul_sum]; exact sum_le_sum fun j _ => hl i j

theorem bias_le (X : Type) [Fintype X] [DecidableEq X] (b : ℝ) :
    b • bias X ≤ |b| • imbalance X := by
  have he : bias X = ∑ m ∈ countsSet X, ∑ k ∈ countsSet X, ((m:ℝ)-k) • sectionAt X m k := by
    simp only [← bias_total,← Finset.mul_sum,counts_sum,Matrix.mul_one]
  rw [he,imbalance]
  simp only [Finset.smul_sum,smul_smul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => smul_le_smul_of_nonneg_right ?_
    (section_cut _ _ _).ge
  rw [← abs_mul]
  exact le_abs_self _

end Fermi

end Exciton
