module

public import Exciton.SunCircle

/-! Symmetric finite real shifts with the size of each shift measured on the short arc. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def offset (R h : ℝ) (m : ℕ) := min (m*h) (period R-m*h)

def pair (L y s : ℝ) := kernel L (y-s) + kernel L (y+s)

theorem coeff_pos (R h : ℝ) (hm : m ≤ n) : 0 < coeff R h n m := by
  let e : Fin m ↪ Fin n := ⟨Fin.castLE hm,fun i j h => Fin.ext (congrArg (@Fin.val n) h)⟩
  refine sum_pos (fun s _ => exp_pos _) ⟨univ.map e,?_⟩
  simp only [mem_filter,mem_univ,card_map,card_univ,Fintype.card_fin,and_self]

theorem Mesh.offset_nn (q : Mesh R h n) (hm : m ∈ core n) : 0 ≤ offset R h m := by
  have hh := q.step
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast (core_iff.mp hm).2.le
  rw [offset,← q.length]
  exact le_min (by positivity) (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hm' hh.le))

theorem offset_le (R h : ℝ) (m : ℕ) : offset R h m ≤ period R / 2 := by
  unfold offset
  exact min_le_iff.mpr (by rcases le_total ((m:ℝ)*h) (period R/2) with hl|hl
                           · exact Or.inl hl
                           exact Or.inr (by linarith))

theorem pair_arc (L y s : ℝ) : pair L y (L-s) = pair L y s := by
  rw [pair,pair,show y-(L-s) = y+s-L by ring,show y+(L-s) = y-s+L by ring,
    (kernel_period L).sub_eq,kernel_period L (y-s),add_comm]

theorem pair_offset (R h : ℝ) (m : ℕ) (y : ℝ) :
    pair (period R) y (offset R h m) = pair (period R) y (m*h) := by
  unfold offset
  rcases le_total ((m:ℝ)*h) (period R-m*h) with he|he
  · rw [min_eq_left he]
  rw [min_eq_right he,pair_arc]

theorem Mesh.real_shifts (q : Mesh R h n) (y : ℝ) :
    train R h n y = kernel (period R) y +
      ∑ m ∈ core n, (coeff R h n m/2) * pair (period R) y (offset R h m) := by
  have ht := q.train_even y
  rw [train,train,kernel_even] at ht
  have he (m : ℕ) : kernel (period R) (-y-m*h) = kernel (period R) (y+m*h) := by
    rw [show -y-m*h = -(y+m*h) by ring,kernel_even]
  simp only [he] at ht
  rw [train]
  simp only [pair_offset]
  simp only [pair,div_mul_eq_mul_div,mul_add,← sum_div,sum_add_distrib]
  linarith

end Exciton.Solis
