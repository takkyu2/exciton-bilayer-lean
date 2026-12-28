module

public import Exciton.SolarReverse
public import Exciton.SolarNear

/-! A mass-free interval around the endpoint and a uniform small-angle bound for the product. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


structure Fine (R h : ℝ) (n : ℕ) (d x : ℝ) : Prop extends Mesh R h n where
  large : 16 ≤ d
  tiny : h ≤ 1
  cap : (n:ℝ) ≤ exp d
  size : 8*d ≤ h*x
  width : (2*x)^2/R ≤ h/2
  error : h^2 + 2/(h*R) ≤ 1/32

theorem Fine.extent (q : Fine R h n d x) : 8*d ≤ x := by
  have hp : 0 ≤ x := nonneg_of_mul_nonneg_right
    ((show 0 ≤ 8*d by linarith only [q.large]).trans q.size) q.step
  exact q.size.trans (mul_le_of_le_one_left hp q.tiny)

theorem Fine.low (q : Fine R h n d x) (hy : y ≤ x) :
    score R h n y ≤ 1 ∧ advance R h n y ≤ 1 := by
  have h₀ : 0 ≤ 2*x := by linarith only [q.extent,q.large]
  have he (i : Fin n) : h*(y-node R h i.val) ≤ -d := by
    have hn := q.start_far i.val i.isLt h₀ q.width
    have hh := mul_le_mul_of_nonneg_left (show y-node R h i.val ≤ -x by linarith) q.step.le
    linarith only [hh,q.size,q.large]
  have ht : (∑ _ : Fin n, exp (-d)) ≤ 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,
      div_le_one (exp_pos _)]
    exact q.cap
  constructor
  · exact (sum_le_sum fun i _ => (soft_le _).trans (exp_le_exp.mpr (he i))).trans ht
  unfold advance roll
  exact (sum_le_sum fun i _ => (mul_le_of_le_one_left (step_pos _).le q.tiny).trans
    ((step_bound _).trans (exp_le_exp.mpr (he i)))).trans ht

theorem Fine.high (q : Fine R h n d x) (hy : y ∈ Set.Icc x (period R/2)) :
    score R h n y-y^2/2 ≤ -d-y^2/64 := by
  have hz : 128 ≤ y := by linarith only [hy.1,q.extent,q.large]
  have ht : 0 ≤ y := by linarith
  have hy' : y ∈ Set.Icc 0 (period R/2) := ⟨ht,hy.2⟩
  obtain ⟨h₁,h₂⟩ := q.low (by linarith only [q.extent,q.large] : 0 ≤ x)
  have hu := q.score_le (show y ∈ Set.Icc 0 (period R) from
    ⟨ht,by linarith only [hy.2,ht]⟩)
  rw [primitive] at hu
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ ht,hu,cost_lower q.pos hy',
    mul_le_mul_of_nonneg_right q.error (sq_nonneg y),mul_le_mul_of_nonneg_right hz ht,
    hz,hy.1,q.extent]

theorem Fine.coeff_small (q : Fine R h n d x) (hm : 0 < m) (hm' : m ≤ n)
    (hy : m*h ≤ x) :
    coeff R h n m ≤ exp (-d-((m:ℝ)*h)^2/64) := by
  have hh : h ≤ m*h := le_mul_of_one_le_left q.step.le (by exact_mod_cast hm)
  have hp := q.step.trans_le hh
  have he := coeff_test R h hm' x
  rw [gaussian,bare] at he
  apply le_of_mul_le_mul_right (a:=exp (-((x-m*h)^2)/2)) _ (exp_pos _)
  refine he.trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [(q.low le_rfl).1,mul_le_mul_of_nonneg_right hy hp.le,
    mul_le_mul_of_nonneg_right hh (hp.le.trans hy),q.size,q.large,sq_nonneg ((m:ℝ)*h)]

theorem Fine.half (q : Fine R h n d x) (hm : 0 < m) (hm' : m ≤ n)
    (hc : m*h ≤ period R/2) :
    coeff R h n m ≤ exp (-d-((m:ℝ)*h)^2/64) := by
  rcases le_total ((m:ℝ)*h) x with hy|hy
  · exact q.coeff_small hm hm' hy
  have he := coeff_test R h hm' (m*h)
  rw [sub_self,gaussian,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,mul_one,
    bare] at he
  exact he.trans (exp_le_exp.mpr (q.high ⟨hy,hc⟩))

end Exciton.Solis
