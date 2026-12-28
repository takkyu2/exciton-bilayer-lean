module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Vertical Fourier coefficients on a strip. Translation of the line of integration is justified on closed rectangles. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Complex intervalIntegral

variable {f : ℂ → ℂ} {R M x y r : ℝ}

def turn : ℝ := 2 * π
theorem turn_pos : 0 < turn := by unfold turn; positivity
theorem turn_ne : turn ≠ 0 := turn_pos.ne'

def posLine (x t : ℝ) : ℂ := x + t * I
@[simp] theorem line_re (x t : ℝ) : (posLine x t).re = x := by simp [posLine]
@[simp] theorem line_im (x t : ℝ) : (posLine x t).im = t := by simp [posLine]
@[simp] theorem line_eta (z : ℂ) : posLine z.re z.im = z := by simp [posLine]

structure Band (f : ℂ → ℂ) (R M : ℝ) : Prop where
  periodic : Function.Periodic f (↑turn * I)
  diff : ∀ z, |z.re| ≤ R → DifferentiableAt ℂ f z
  bound : ∀ z, |z.re| ≤ R → ‖f z‖ ≤ M

def cyl (f : ℂ → ℂ) (x : ℝ) (n : ℤ) : ℂ :=
  (1/turn:ℝ) • ∫ t in (0:ℝ)..turn, cexp (-↑n * (↑t * I)) * f (posLine x t)

theorem exp_turn (n : ℤ) : cexp (↑n * (↑turn * I)) = 1 := by
  simp [turn]

theorem e_periodic (n : ℤ) : Function.Periodic (fun z : ℂ => cexp (↑n * z)) (↑turn * I) := by
  intro z
  simp only [mul_add,Complex.exp_add,exp_turn,mul_one]

theorem vertical_eq (hf : Function.Periodic f (↑turn * I))
    (hd : ∀ z, |z.re| ≤ R → DifferentiableAt ℂ f z)
    (hx : |x| ≤ R) (hy : |y| ≤ R) :
    (∫ t in (0:ℝ)..turn, f (posLine x t)) = ∫ t in (0:ℝ)..turn, f (posLine y t) := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f (posLine x 0)
    (posLine y turn) (by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      apply hd
      apply abs_le.mpr
      apply Set.uIcc_subset_Icc (show x ∈ Set.Icc (-R) R from abs_le.mp hx)
        (show y ∈ Set.Icc (-R) R from abs_le.mp hy)
      simpa only [line_re] using (show z.re ∈ Set.uIcc (posLine x 0).re (posLine y turn).re from hz.1))
  simp only [line_re,line_im,ofReal_zero,zero_mul,add_zero,hf _,sub_self,zero_add,
    smul_eq_mul,sub_eq_zero] at h
  exact (mul_left_cancel₀ I_ne_zero h).symm

theorem Band.cyl_move (hf : Band f R M) (hx : |x| ≤ R) (hy : |y| ≤ R) (n : ℤ) :
    cyl f x n = cexp (↑n * (↑x-↑y)) * cyl f y n := by
  let g := fun w : ℂ => cexp (↑(-n) * w) * f w
  have he := vertical_eq (f := g) ((e_periodic (-n)).mul hf.periodic)
    (fun z hz => ((differentiableAt_id.const_mul _).cexp).mul (hf.diff z hz)) hx hy
  have ht (s : ℝ) : (1/turn:ℝ) • (∫ t in (0:ℝ)..turn, g (posLine s t)) =
      cexp (-↑n * ↑s) * cyl f s n := by
    simp only [cyl,g,posLine,Int.cast_neg,mul_add,Complex.exp_add,mul_assoc,
      integral_const_mul,mul_smul_comm]
  have hh := congrArg ((1/turn:ℝ) • ·) he
  rw [ht,ht] at hh
  apply mul_left_cancel₀ (Complex.exp_ne_zero (-↑n * ↑x))
  rw [hh,← mul_assoc,← Complex.exp_add]
  congr 2
  ring

theorem Band.cyl_le (hf : Band f R M) (hx : |x| ≤ R) (n : ℤ) :
    ‖cyl f x n‖ ≤ M := by
  rw [cyl,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr turn_pos)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const (C := M) ?_)
    (one_div_pos.mpr turn_pos).le).trans_eq ?_
  · intro t _
    rw [norm_mul,Complex.norm_exp]
    simpa using hf.bound (posLine x t) (by simpa using hx)
  rw [sub_zero,abs_of_pos turn_pos]
  field_simp [turn_ne]

theorem Band.geometric (hf : Band f R M) (hx : |x| ≤ r) (hr : r ≤ R) (n : ℕ) :
    ‖cyl f x ↑n‖ ≤ M * Real.exp (r-R)^n ∧ ‖cyl f x (-↑n)‖ ≤ M * Real.exp (r-R)^n := by
  have hM := (norm_nonneg _).trans (hf.bound (x:ℂ) (hx.trans hr))
  have hR := (abs_nonneg x).trans (hx.trans hr)
  have hx' := abs_le.mp hx
  have hp : |R| ≤ R := (abs_of_nonneg hR).le
  have hn : |-R| ≤ R := by rwa [abs_neg]
  rw [← Real.exp_nat_mul]
  constructor
  · rw [hf.cyl_move (hx.trans hr) hp,norm_mul,mul_comm,Complex.norm_exp]
    apply mul_le_mul (hf.cyl_le hp _) _ (Real.exp_pos _).le hM
    simp only [Int.cast_natCast,Complex.mul_re,Complex.natCast_re,Complex.sub_re,
      Complex.ofReal_re,Complex.natCast_im,zero_mul,sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hx'.2 _) (Nat.cast_nonneg _))
  rw [hf.cyl_move (hx.trans hr) hn,norm_mul,mul_comm,Complex.norm_exp]
  apply mul_le_mul (hf.cyl_le hn _) _ (Real.exp_pos _).le hM
  rw [Real.exp_le_exp]
  simp
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end Exciton.Cold
