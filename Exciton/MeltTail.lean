module

public import Exciton.LedgeScale

/-! An elementary uniform threshold for a polynomial times an exponential tail. -/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open Real
variable {S C e v l t p q s d : ℝ}

theorem poly_exp {A c : ℝ} (ha : 0 < A)  (n : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ M : ℝ, L ≤ M → c*M^n ≤ exp (A*M) := by
  let D := (n+1:ℝ)/A
  have hd : 0 < D := by unfold D; positivity
  refine ⟨max 1 (c*D^(n+1)),le_max_left ..,?_⟩
  intro M hm
  have hp : 0 < M := zero_lt_one.trans_le ((le_max_left ..).trans hm)
  have he : A*M = ((n+1:ℕ):ℝ)*(M/D) := by
    unfold D; push_cast; field_simp
  rw [he,exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ M/D)
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (n+1))
  rw [div_pow,le_div_iff₀ (by positivity),pow_succ M]
  linarith only [mul_le_mul_of_nonneg_right ((le_max_right ..).trans hm) (pow_nonneg hp.le n)]

def tinyStep (M : ℝ) := 1/M^20

theorem contour_threshold :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ M : ℝ, L ≤ M → ∀ b : ℝ, 1 ≤ b → 4*b+1 ≤ M →
      (4*b+1)*exp (-M/12) ≤ bendSize (tinyStep M)*area M b := by
  obtain ⟨L,hL,ha⟩ := poly_exp (c:=2*10^20) (by norm_num : (0:ℝ)<13/192) 41
  refine ⟨L,hL,fun M hm b hb ht => ?_⟩
  have hp := zero_lt_one.trans_le (hL.trans hm)
  have hu : 0 ≤ bendSize (tinyStep M) := by unfold bendSize; positivity
  apply (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (area_lower hp hb) hu)
  rw [show -M/64 = -M/12+13/192*M by ring,exp_add,bendSize,tinyStep]
  field_simp
  rw [show M*13/192 = 13/192*M by ring]
  linarith only [ha M hm]

end Exciton.Glide
