module

public import Exciton.Crest

/-! First differences and centered second differences of a bounded real part. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

variable {F G : ℂ → ℝ}

def Within (F : ℂ → ℝ) (b : ℝ) := ∀ z : ℂ, ‖z‖ ≤ 2 → |F z| ≤ b

theorem norm_shift (hx : |x| ≤ 1/4) (hz : z ∈ ball (0:ℂ) (3/2)) :
    ‖(x:ℂ)+z‖ ≤ 2 := by
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith [mem_ball_zero_iff.mp hz]

theorem Within.upper (hb : Within F b) (hx : |x| ≤ 1/4) (hz : z ∈ ball (0:ℂ) (3/2)) :
    F (x+z) - F x ≤ 2*b := by
  have ha := hb _ (norm_shift hx hz)
  have hd := hb x (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith)
  linarith [(abs_le.mp ha).2,(abs_le.mp hd).1]

theorem DiscReal.lip (hf : DiscReal F) (hb : Within F b) (hp : 0 < b)
    (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4) :
    |F y - F x| ≤ 4*b*|y-x| := by
  obtain ⟨L,hd,h₀,he⟩ := hf.normalize hx
  let z : ℂ := ↑(y-x)
  have hw : ‖z‖ = |y-x| := by rw [show z = (↑(y-x):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
  have hyx : |y-x| ≤ 1/2 := by linarith [abs_sub y x]
  have hz : z ∈ ball (0:ℂ) (3/2) := by rw [mem_ball_zero_iff,hw]; linarith
  have hh := (Complex.abs_re_le_norm _).trans
    (Complex.borelCaratheodory_zero (show 0 < 2*b by positivity) hd
      (fun w hw => (he w hw).le.trans (hb.upper hx hw)) (by norm_num) hz h₀)
  rw [he z hz,show (x:ℂ)+z = y by simp [z],hw] at hh
  refine hh.trans ((div_le_iff₀ (by linarith)).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left hyx (show 0 ≤ 4*b*|y-x| by positivity)]

theorem DiscReal.curve (hf : DiscReal F) (hb : Within F b) (hp : 0 < b)
    (hx : |x| ≤ 1/4) (hu : |u| ≤ 1) :
    |F (↑(x+u)) + F (↑(x-u)) - 2*F x| ≤ 64*b*u^2 := by
  obtain ⟨L,hd,h₀,he⟩ := hf.normalize hx
  have ht := difference_bound (show 0 < 2*b by positivity) hd h₀
    (fun w hw => (he w hw).le.trans (hb.upper hx hw))
  have hh (v : ℝ) (hv : |v| ≤ 1) :
      |F (↑(x+v))-F x - v*(deriv L 0).re| ≤ 16*(2*b)*v^2 := by
    have hw : ‖(v:ℂ)‖ = |v| := by rw [Complex.norm_real,Real.norm_eq_abs]
    have ha := (Complex.abs_re_le_norm _).trans (ht v (hw.le.trans hv))
    rw [Complex.sub_re,he _ (by rw [mem_ball_zero_iff,hw]; linarith),
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hw,sq_abs,← Complex.ofReal_add] at ha
    exact ha
  have h₁ := abs_le.mp (hh u hu)
  have h₂ := abs_le.mp (hh (-u) (by simpa))
  rw [← sub_eq_add_neg] at h₂
  rw [abs_le]
  constructor <;> linarith


end Glide

end Exciton
