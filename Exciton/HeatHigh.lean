module

public import Exciton.HeatSeparate
public import Exciton.HeatBlend
public import Exciton.HeatArea

/-! A quantitative leakage estimate retaining the full population outside the low multiplet. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B C P Q R S : Mat I} {D : Mat J} {W : Matrix I J ℂ} {G : Mat K}
    {Y : Matrix K L ℂ} {γ ρ : ℝ}

open scoped MatrixOrder
open intervalIntegral
variable {a b c t : ℝ}

variable {H : Mat I}

theorem Separated.perturbed (hs : Separated H P Q a) (hb : ‖B‖ ≤ b) :
    Growth (H+B) b := by
  simpa only [zero_add] using hs.growth.add (Growth.norm hb)

theorem Separated.leakage [Nonempty I] (hs : Separated H P Q a) (hb : ‖B‖ ≤ b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖exp (t • (H+B)) * Q‖ ≤ Real.exp (t * -a) + (Real.exp b * b) * (1/a) := by
  have hb' := (norm_nonneg _).trans hb
  let K := H + (-a) • P
  let f := fun s => Real.exp b * b * Real.exp ((t-s)* -a)
  have he (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) t) :
      ‖blend (H+B) ((H+B)*Q-Q*K) K t s‖ ≤ f s := by
    have h1 := (hs.perturbed hb).segment (t:=s) ⟨h.1,h.2.trans ht.2⟩ hb'
    have h2 : ‖B*Q‖ ≤ b := (norm_mul_le ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hs.norm).trans hb)
    have h3 := (hs.full.scale (sub_nonneg.mpr h.2)).exp_le
    rw [blend,hs.q_right]
    exact (norm_mul_le ..).trans (mul_le_mul
      ((norm_mul_le ..).trans (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le))
      h3 (norm_nonneg _) (by positivity))
  have hh := blend_bound (H+B) Q K ht.1 (by unfold f; fun_prop : Continuous f) he
  have hi : ‖Q * exp (t • K)‖ ≤ Real.exp (t * -a) :=
    (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hs.norm).trans
      (hs.full.scale ht.1).exp_le)
  calc
    _ ≤ ‖Q * exp (t • K)‖ + ‖exp (t • (H+B)) * Q - Q * exp (t • K)‖ := by
      rw [add_comm ‖Q * exp (t • K)‖]
      simpa only [sub_add_cancel] using norm_add_le (exp (t • (H+B)) * Q - Q * exp (t • K))
        (Q * exp (t • K))
    _ ≤ _ := by
      refine add_le_add hi (hh.trans ?_)
      unfold f
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (right_area hs.pos t) (by positivity)


end Virtual

end Exciton
