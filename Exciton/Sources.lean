module

public import Exciton.ZeroFree
public import Exciton.ArrayModel

/-! Two independent complex number sources in the rotated coordinates. The sources are dimensionless. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

abbrev Source := Bool → ℂ

def couple (z : Source) (q : Q) := z false * (q.1:ℂ) + z true * (q.2:ℂ)

@[simp] theorem couple_zero (z : Source) : couple z 0 = 0 := by simp [couple]
@[simp] theorem couple_zero_left (q : Q) : couple 0 q = 0 := by simp [couple]

theorem couple_add (z : Source) (q r : Q) : couple z (q+r) = couple z q + couple z r := by
  simp only [couple,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

theorem couple_neg (z : Source) (q : Q) : couple z (-q) = -couple z q := by
  simp [couple,add_comm]

theorem couple_tag (z : Source) (b : Bool) : couple z (tag b) = z b := by
  cases b <;> simp [tag,couple]

def Strip (β : ℝ) (z : Source) := ∀ b, |(z b).re| ≤ 99 * β / 100

variable {X : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {K R : Op (Mode X)} {u : Mode X} {z : Source} {β : ℝ}

def source (d : Pairing X) (z : Source) : Op (Mode X) :=
  diagonal (fun s => couple z (qsum d s))

def shifted (d : Pairing X) (K : Op (Mode X)) (β : ℝ) (z : Source) :=
  K + β⁻¹ • source d z

def base (d : Pairing X) (β : ℝ) (z : Source) :=
  shifted d (freeGen d) β z

def rate (d : Pairing X) (β : ℝ) (z : Source) (u : Mode X) :=
  (cost d u.1:ℂ) - (β⁻¹:ℝ) • couple z (ch d u)

omit [Fintype X] in
theorem rate_lower (hb : 0 < β) (hz : Strip β z) (d : Pairing X) (u : Mode X) :
    1/100 ≤ (rate d β z u).re := by
  have he : 1 ≤ (cost d u.1:ℝ) := by unfold cost; split_ifs <;> norm_num
  have h := abs_le.mp (hz u.2)
  have ht : (couple z (ch d u)).re ≤ 99 * β / 100 := by
    rw [ch]
    split
    · rw [couple_tag]; exact h.2
    rw [couple_neg,couple_tag,Complex.neg_re]; linarith
  rw [rate,Complex.sub_re,Complex.natCast_re,Complex.real_smul,Complex.re_ofReal_mul]
  have : β⁻¹ * (couple z (ch d u)).re ≤ 99/100 := by
    rw [inv_mul_le_iff₀ hb]; linarith
  linarith

theorem source_comm (h : Moves d K 0) (z : Source) : Commute K (source d z) := by
  rw [Commute,SemiconjBy,source]
  ext s t
  rw [mul_diagonal,diagonal_mul]
  by_cases ht : K s t = 0
  · simp [ht]
  rw [h s t ht,add_zero,mul_comm]

omit [Fintype X] in
theorem base_transpose (d : Pairing X) (β : ℝ) (z : Source) : (base d β z)ᵀ = base d β z := by
  simp [base,shifted,freeGen,source]

theorem base_defect (d : Pairing X) (β : ℝ) (z : Source) (u : Mode X) :
    defect (base d β z) (bit u true) (rate d β z u) = 0 := by
  ext s t
  simp only [defect,base,shifted,source,freeGen,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,diagonal_mul,
    mul_diagonal,Matrix.zero_apply,Complex.real_smul,smul_eq_mul]
  by_cases hn : bit u true s t = 0
  · simp [hn]
  have hq := bit_moves d u true s t hn
  have hE : energy d s = energy d t + cost d u.1 := by
    rw [bit_apply] at hn
    split at hn
    · next h =>
      have h' := of_decide_eq_true h.1
      rw [h.2,flipAt,ite_eq_left h',energy,energy,← add_sum_erase _ _ h',add_comm]
    contradiction
  simp only [hq,ite_true,couple_add,hE,Nat.cast_add,rate,Complex.real_smul]
  ring

omit [Fintype X] in
theorem base_plus (d : Pairing X) (R : Op (Mode X)) (β : ℝ) (z : Source) :
    shifted d (freeGen d + R) β z = base d β z + R := by
  rw [shifted,base,shifted,add_right_comm]

theorem defect_eq (d : Pairing X) (R : Op (Mode X)) (β : ℝ) (z : Source) (u : Mode X) :
    defect (base d β z + R) (bit u true) (rate d β z u) =
      -bracket (bit u true) R := by
  have he := base_defect d β z u
  change _ = -(bit u true * R - R * bit u true)
  rw [defect,Matrix.add_mul,Matrix.mul_add]
  rw [defect] at he
  rw [show base d β z * bit u true + R * bit u true -
    (bit u true * base d β z + bit u true * R) + rate d β z u • bit u true =
    (base d β z * bit u true - bit u true * base d β z + rate d β z u • bit u true)
    - (bit u true * R - R * bit u true) by abel,he,zero_sub]

end Exciton.Cold
