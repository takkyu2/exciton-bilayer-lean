module

public import Exciton.SunPeriod
public import Exciton.SunSeries

/-! Exact splitting of a periodic Gaussian mixture into an interior and its two exterior tails. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def core (n : ℕ) := (range n).erase 0

theorem core_iff : m ∈ core n ↔ 0 < m ∧ m < n := by
  simp only [core,mem_erase,mem_range,ne_eq,Nat.pos_iff_ne_zero]

theorem top_out (n : ℕ) : n ∉ core n := fun h => (lt_irrefl _ (core_iff.mp h).2)

theorem core_reverse (F : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ core n, F (n-m) = ∑ m ∈ core n, F m := by
  refine sum_bij' (fun i _ => n-i) (fun i _ => n-i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals simp only [core_iff]; intros; omega

theorem Mesh.bare_flip (q : Mesh R h n) (y : ℝ) :
    bare R h n (period R-y) = bare R h n y := by
  rw [expand_score,expand_score,← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have he := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,q.coeff_flip he,Nat.cast_sub he,sub_mul,q.length]
  rw [show period R-y-(period R-i*h) = -(y-i*h) by ring,gaussian_even]

theorem Mesh.central (q : Mesh R h n) (y : ℝ) :
    bare R h n y = gaussian y + gaussian (y-period R) +
      ∑ i ∈ core n, coeff R h n i * gaussian (y-i*h) := by
  rw [expand_score,sum_range_succ,← sum_erase_add _ _ (mem_range.mpr q.num),coeff_zero,
    Nat.cast_zero,zero_mul,sub_zero,one_mul,q.coeff_top,q.length,one_mul,core]
  ring

def train (R h : ℝ) (n : ℕ) (y : ℝ) :=
  kernel (period R) y + ∑ m ∈ core n, coeff R h n m * kernel (period R) (y-m*h)

theorem train_period (R h : ℝ) (n : ℕ) : Function.Periodic (train R h n) (period R) := by
  intro y
  rw [train,train,kernel_period (period R) y]
  congr 1
  exact sum_congr rfl fun m _ => by rw [add_sub_right_comm,kernel_period (period R) (y-m*h)]

theorem Mesh.train_even (q : Mesh R h n) (y : ℝ) : train R h n (-y) = train R h n y := by
  rw [train,train,kernel_even,← core_reverse (fun m => coeff R h n m *
    kernel (period R) (y-m*h))]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  have he := (core_iff.mp hm).2.le
  rw [q.coeff_flip he,Nat.cast_sub he,sub_mul,q.length,← kernel_even _ (-y-_)]
  rw [show y-(period R-m*h) = -(-y-m*h)-period R by ring]
  exact congrArg _ ((kernel_period (period R)).sub_eq _).symm

theorem part_bare (R h : ℝ) (n m k : ℕ) (y : ℝ) :
    bare R h n y * part R h n m k y =
      coeff R h n m * gaussian (y+tailArg R h m k) := by
  rw [bare,part,mul_left_comm,← exp_add,gaussian]
  congr 2
  ring

theorem Fine.left_sum (q : Fine R h n d x) (hm : 0 < m) (hm' : m ≤ n) (hy : -1 < y) :
    HasSum (fun k => coeff R h n m * gaussian (y+tailArg R h m k))
      (bare R h n y * series (part R h n m) y) := by
  simpa only [part_bare] using (((q.terms hm hm').1.finite hy).mul_left (bare R h n y))

end Exciton.Solis
