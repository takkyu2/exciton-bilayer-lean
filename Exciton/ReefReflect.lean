module

public import Exciton.ReefVertical

/-! Cancel both linear terms by reflection at a common real source. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

def Reflected (f : ℂ → ℂ) := ∀ z, conj (f z) = f (conj z)

theorem Shape.vertical (hf : Shape f M δ R) (hr : Reflected f)
    (hx : |x| ≤ 1/4) (hy : |y| ≤ 1) :
    ‖f (x+y*Complex.I) / f x‖ ≤ bell (M/4) y := by
  obtain ⟨d,L,h₁,h₂⟩ := hf.off_axis hx
  let z := (y:ℂ)*Complex.I
  have hz : ‖z‖ ≤ 1 := (imag_size y).le.trans hy
  have hn : ‖-z‖ ≤ 1 := by rwa [norm_neg]
  have he : ‖f (x+z)/f x‖ = ‖f (x+ -z)/f x‖ := by
    rw [← Complex.norm_conj (f (x+z)/f x),map_div₀,hr,hr,Complex.conj_ofReal,
      map_add,Complex.conj_ofReal]
    simp [z]
  apply le_of_sq_le_sq _ (bell_pos ..).le
  change ‖f (x+z)/f x‖^2 ≤ _
  rw [sq]
  conv_lhs => rhs; rw [he]
  rw [← norm_mul,h₂ z hz,h₂ _ hn,← Complex.exp_add,Complex.norm_exp,
    show (M:ℂ)*z^2/4 + z*d + L z + ((M:ℂ)*(-z)^2/4 + -z*d + L (-z)) =
      (M:ℂ)*z^2/2 + (L z+L (-z)) by ring]
  have hv : z^2 = -(y:ℂ)^2 := by unfold z; rw [mul_pow,Complex.I_sq]; ring
  rw [hv,bell,sq (Real.exp _),← Real.exp_add,Real.exp_le_exp]
  have ha := (Complex.re_le_norm _).trans (h₁ z hz)
  have hb := (Complex.re_le_norm _).trans (h₁ _ hn)
  rw [norm_neg] at hb
  rw [show ‖z‖ = |y| from imag_size y,sq_abs] at ha hb
  have hh := mul_le_mul_of_nonneg_right hf.small (mul_nonneg hf.positive.le (sq_nonneg y))
  rw [show (M:ℂ)* -(y:ℂ)^2/2 = ((M* -y^2/2:ℝ):ℂ) by push_cast; rfl,
    Complex.add_re,Complex.ofReal_re,Complex.add_re]
  linarith only [ha,hb,hh,mul_nonneg hf.positive.le (sq_nonneg y)]

end Exciton.Glide
