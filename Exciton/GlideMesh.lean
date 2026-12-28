module

public import Exciton.GlideBell

/-! A centered number grid and the map rounding halfway towards its pivot. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

abbrev Grid (n : ℕ) := Fin (2*n+1)

def pivot (n : ℕ) : Grid n := ⟨n,by omega⟩

def half (j : Grid n) : Grid n :=
  ⟨if j.val < n then (j.val+n+1)/2 else (j.val+n)/2, by split <;> omega⟩

def scale (n : ℕ) (R : ℝ) := 2*Real.pi*R/(2*(n:ℝ)+1)

def sample (R : ℝ) (j : Grid n) := ((j.val:ℝ)-n)*scale n R

def totalBell (n : ℕ) (M R : ℝ) := ∑ j : Grid n, bell M (sample R j)

theorem half_small (j : Grid n) (R : ℝ) :
    2 * |sample R (half j)| ≤ |sample R j| := by
  rw [sample,sample,abs_mul,abs_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rcases lt_or_ge j.val n with h|h
  · have hl : (j.val:ℝ) ≤ n := by exact_mod_cast h.le
    have ha' : (n:ℝ)+j.val ≤ 2*(half j).val := by
      exact_mod_cast (show n+j.val ≤ 2*(half j).val by simp [half,h]; omega)
    have hb : ((half j).val:ℝ) ≤ n := by
      exact_mod_cast (show (half j).val ≤ n by simp [half,h]; omega)
    rw [abs_of_nonpos (sub_nonpos.mpr hb),abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith
  have hl : (n:ℝ) ≤ j.val := by exact_mod_cast h
  have ha : 2*((half j).val:ℝ) ≤ n+j.val := by
    exact_mod_cast (show 2*(half j).val ≤ n+j.val by simp [half,not_lt.mpr h]; omega)
  have hb : (n:ℝ) ≤ (half j).val := by
    exact_mod_cast (show n ≤ (half j).val by simp [half,not_lt.mpr h]; omega)
  rw [abs_of_nonneg (sub_nonneg.mpr hb),abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

theorem sample_bound (hR : 1 ≤ R) (j : Grid n) :
    |sample R j| ≤ Real.pi * R := by
  have hp : 0 < R := by linarith
  have hh : |(j.val:ℝ)-n| ≤ n := by
    have ht : (j.val:ℝ) ≤ 2*n := by exact_mod_cast (show j.val ≤ 2*n by omega)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j.val],by linarith⟩
  rw [sample,abs_mul,scale,abs_of_pos (show 0 < 2*Real.pi*R/(2*(n:ℝ)+1) by positivity)]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [show 0 < Real.pi*R by positivity]

theorem bell_one (n : ℕ) (M R : ℝ) : 1 ≤ totalBell n M R := by
  apply le_trans _ (single_le_sum (f:=fun j : Grid n => bell M (sample R j))
    (fun i _ => (bell_pos ..).le) (mem_univ (pivot n)))
  simp [pivot,sample,bell]

end Glide

end Exciton
