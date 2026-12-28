module

public import Exciton.SleetFull

/-! Finite shifts, their normalized weights and the negative logarithm of the total weight. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {I : Type} [Fintype I] {U : I → E → ℝ} {G : I → E → E}
    {J : I → E → E →ₗ[ℝ] E} {ρ : I → ℝ} {q : I → E}

def pay (U : I → E → ℝ) (x : E) := ∑ i, Real.exp (-U i x)
def fee (U : I → E → ℝ) (x : E) := -Real.log (pay U x)
def freq (U : I → E → ℝ) (x : E) (i : I) := Real.exp (-U i x) / pay U x
def bias (ρ : I → ℝ) (q : I → E) := ∑ i, ρ i • q i
def sway (U : I → E → ℝ) (G : I → E → E) (x : E) :=
  bias (freq U x) (fun i => G i x)

def penalty (ρ : I → ℝ) (q : I → E) : E →ₗ[ℝ] E :=
  (∑ i, ρ i • ray (q i)) - ray (bias ρ q)

def averageH (U : I → E → ℝ) (J : I → E → E →ₗ[ℝ] E) (x : E) :=
  ∑ i, freq U x i • J i x

def rangeH (U : I → E → ℝ) (G : I → E → E) (J : I → E → E →ₗ[ℝ] E) (x : E) :=
  averageH U J x - penalty (freq U x) (fun i => G i x)

theorem dot_bias (ρ : I → ℝ) (q : I → E) (y : E) :
    dot y (bias ρ q) = ∑ i, ρ i * dot y (q i) := by
  simp only [bias,map_sum,map_smul,smul_eq_mul]

theorem penalty_apply (ρ : I → ℝ) (q : I → E) (y : E) :
    penalty ρ q y = (∑ i, ρ i • (dot y (q i) • q i)) -
      dot y (bias ρ q) • bias ρ q := by
  simp only [penalty,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    ray_apply,dot_swap _ y]

theorem penalty_test (ρ : I → ℝ) (q : I → E) (y w : E) :
    dot w (penalty ρ q y) = (∑ i, ρ i * (dot y (q i) * dot w (q i))) -
      dot y (bias ρ q) * dot w (bias ρ q) := by
  simp only [penalty_apply,map_sub,map_sum,map_smul,smul_eq_mul]

theorem penalty_swap (ρ : I → ℝ) (q : I → E) (y w : E) :
    dot w (penalty ρ q y) = dot y (penalty ρ q w) := by
  simp only [penalty_test,mul_comm]

theorem avgH_apply (U : I → E → ℝ) (J : I → E → E →ₗ[ℝ] E) (x y : E) :
    averageH U J x y = ∑ i, freq U x i • J i x y := by
  simp only [averageH,LinearMap.sum_apply,LinearMap.smul_apply]

theorem rangeH_symm (h : ∀ i, Jet (U i) (G i) (J i) D) (x y w : E) :
    dot w (rangeH U G J x y) = dot y (rangeH U G J x w) := by
  simp only [rangeH,LinearMap.sub_apply,map_sub,avgH_apply,map_sum,map_smul,smul_eq_mul]
  rw [penalty_swap]
  congr 1
  exact sum_congr rfl fun i _ => by rw [(h i).symm]

variable [Nonempty I]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem pay_pos (U : I → E → ℝ) (x : E) : 0 < pay U x :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem freq_pos (U : I → E → ℝ) (x : E) (i : I) : 0 < freq U x i :=
  div_pos (Real.exp_pos _) (pay_pos U x)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem freq_sum (U : I → E → ℝ) (x : E) : ∑ i, freq U x i = 1 := by
  simp only [freq,← sum_div]
  exact div_self (pay_pos U x).ne'

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem fee_exact (U : I → E → ℝ) (x : E) : Real.exp (-fee U x) = pay U x := by
  rw [fee,neg_neg,Real.exp_log (pay_pos ..)]

theorem pay_deriv (h : ∀ i, Jet (U i) (G i) (J i) D) (x y : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => pay U (x+t • y))
      (-(pay U (x+s • y) * dot y (sway U G (x+s • y)))) s := by
  have hn (z : E) : -(pay U z * dot y (sway U G z)) =
      ∑ i, Real.exp (-U i z) * -dot y (G i z) := by
    rw [sway,dot_bias,mul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [freq]
    have hu := pay_pos U z
    field_simp
  rw [hn]
  exact HasDerivAt.fun_sum fun i _ => ((h i).value x y s).fun_neg.exp

theorem fee_deriv (h : ∀ i, Jet (U i) (G i) (J i) D) (x y : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => fee U (x+t • y)) (dot y (sway U G (x+s • y))) s := by
  have hp := pay_pos U (x+s • y)
  unfold fee
  convert ((pay_deriv h x y s).log hp.ne').fun_neg using 1
  field_simp

theorem freq_deriv (h : ∀ i, Jet (U i) (G i) (J i) D) (x y : E) (s : ℝ) (i : I) :
    HasDerivAt (fun t : ℝ => freq U (x+t • y) i)
      (freq U (x+s • y) i * (dot y (sway U G (x+s • y))-dot y (G i (x+s • y)))) s := by
  have hp := pay_pos U (x+s • y)
  unfold freq
  convert (((h i).value x y s).fun_neg.exp.fun_div (pay_deriv h x y s) hp.ne') using 1
  field_simp
  ring

end Exciton.Glaze
