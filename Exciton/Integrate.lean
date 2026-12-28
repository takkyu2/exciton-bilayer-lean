module

public import Exciton.Square
public import Exciton.Bell

/-! Projection by two elementary character integrals, and control of the absolute integral in terms of the signed one. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Complex
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source}
    {β M R r : ℝ} {b s : Bool} {x y : ℂ}
variable {u θ : Tilt} {t : ℝ}
open intervalIntegral

theorem series_cont (q : J → Q) (p : J → ℂ) (u : Tilt) :
    Continuous fun θ => series q p (path u θ 1) := by
  unfold series path couple posLine
  fun_prop

theorem bell_cont (q : J → Q) (p : J → ℂ) (u : Tilt) :
    Continuous (bell q p u) := by
  unfold bell loss
  fun_prop

theorem angle_integral (m : ℤ) :
    (∫ t in -π..π, cexp ((m:ℂ)*I*↑t)) = if m = 0 then (turn:ℂ) else 0 := by
  by_cases he : m = 0
  · simp [he,turn,Complex.real_smul]; ring
  rw [ite_eq_right he,integral_exp_mul_complex
    (mul_ne_zero (Int.cast_ne_zero.mpr he) I_ne_zero)]
  have hp : cexp ((m:ℂ)*I*π) = cexp ((m:ℂ)*I*↑(-π)) := by
    rw [Complex.exp_eq_exp_iff_exp_sub_eq_one,Complex.exp_eq_one_iff]
    exact ⟨m,by push_cast; ring⟩
  rw [hp,sub_self,zero_div]

theorem angle_character (q : Q) (u : Tilt) (x y : ℝ) :
    cexp (couple (path u (angles x y) 1) q) =
      cexp (couple (atReal u) q) * cexp ((q.1:ℂ)*I*↑x) * cexp ((q.2:ℂ)*I*↑y) := by
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp [couple,path,angles,posLine,atReal]
  ring

theorem square_term (q : Q) (c : ℂ) (u : Tilt) :
    sqInt (fun θ => cexp (couple (path u θ 1) q) * c) =
      if q = 0 then (turn:ℂ)^2 * c else 0 := by
  simp only [sqInt,rowInt,angle_character,integral_mul_const,integral_const_mul,angle_integral]
  obtain ⟨m,n⟩ := q
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;>
    simp [hm,hn,Prod.mk_eq_zero,couple]
  ring_nf
  simp

theorem square_series (q : J → Q) (p : J → ℂ) (u : Tilt) :
    sqInt (fun θ => series q p (path u θ 1)) = (turn:ℂ)^2 * selected q p := by
  let F (i : J) (θ : Tilt) := cexp (couple (path u θ 1) (q i)) * p i
  have hc (i) : Continuous (F i) := by unfold F path posLine couple; fun_prop
  have h₁ (x : ℝ) : rowInt (fun θ => series q p (path u θ 1)) x = ∑ i, rowInt (F i) x :=
    intervalIntegral.integral_finsetSum
      (f := fun i y => F i (angles x y))
      (fun i _ => (section_cont (hc i) x).intervalIntegrable ..)
  unfold sqInt
  simp_rw [h₁]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (row_cont (hc i)).intervalIntegrable ..)]
  change ∑ i, sqInt (F i) = _
  simp only [F,square_term,selected,sum_filter,Finset.mul_sum,mul_ite,mul_zero]

theorem Window.norm_integral [Nonempty J] (h : Window q p β M) (hu : Saddle q p β u) :
    sqInt (fun θ => ‖series q p (path u θ 1)‖) ≤
      2 * (sqInt (fun θ => series q p (path u θ 1))).re := by
  have hc := bell_cont q p u
  have hs := series_cont q p u
  have hsr : Continuous (fun θ => (series q p (path u θ 1)).re) := Complex.continuous_re.comp hs
  have hd : Continuous (fun θ => bell q p u (half θ) / 32) :=
    (hc.comp half_cont).div_const 32
  have hl := sqInt_mono hc (hsr.add hd) (fun _ hw => (bell_estimate h hu hw).1)
  have hh := sqInt_mono hs.norm (hc.add hd) (fun _ hw => (bell_estimate h hu hw).2)
  have h₁ := sqInt_half hc (bell_nonneg q p u)
  change sqInt (bell q p u) ≤ sqInt (fun θ => (series q p (path u θ 1)).re +
    bell q p u (half θ) / 32) at hl
  change sqInt (fun θ => ‖series q p (path u θ 1)‖) ≤ sqInt
    (fun θ => bell q p u θ + bell q p u (half θ) / 32) at hh
  rw [sqInt_add hsr hd,sqInt_re hs,sqInt_div] at hl
  rw [sqInt_add hc hd,sqInt_div] at hh
  have hn := (norm_nonneg _).trans (sqInt_norm hs)
  linarith

theorem Window.coefficient [Nonempty J] (h : Window q p β M) : CoefficientBound q p β 2 := by
  obtain ⟨u,hu⟩ := h.saddle
  intro r B hB hr
  have hf := series_cont q p u
  have hg := series_cont q r u
  have h₀ := h.norm_integral hu
  have h₁ : ‖sqInt (fun θ => series q r (path u θ 1))‖ ≤
      ‖sqInt (fun θ => series q p (path u θ 1))‖ * (2 * B) := by
    refine (sqInt_norm hg).trans ?_
    refine (sqInt_mono (g := fun θ => ‖series q p (path u θ 1)‖ * B)
      hg.norm (hf.norm.mul continuous_const) (fun θ _ =>
        hr _ (hu.strip (by linarith [h.beta]) θ 1))).trans ?_
    rw [sqInt_mul]
    have ht := h₀.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
      (by norm_num : (0:ℝ) ≤ 2))
    exact (mul_le_mul_of_nonneg_right ht hB).trans_eq (by ring)
  rw [square_series,square_series,norm_mul,norm_mul,mul_assoc] at h₁
  exact le_of_mul_le_mul_left h₁ (norm_pos_iff.mpr (pow_ne_zero _
    (Complex.ofReal_ne_zero.mpr turn_ne)))

end Exciton.Cold
