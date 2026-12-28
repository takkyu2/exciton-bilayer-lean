module

public import Exciton.CoupledHarmonic

/-! Any real-time ordered product acts like its classical amplitude times its total harmonic. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

namespace Zone
variable (h : Zone n v g κ)
include h

theorem flight_cost (w : List Moment) :
    rms (gas n v g) (flight n v g κ w - target n v κ w) ≤
      200 * 32^w.length * jitter n v g κ * (1 + duration w) := by
  have hp := h.jitter_pos
  have ha := gas_adj n v g
  induction w with
  | nil =>
    simp [flight,target,order,amp,wave_zero,rms,scatterSq,duration]
    positivity
  | cons p w ih =>
    let H := gas n v g
    let R := target n v κ w
    let A := flight n v g κ w
    let B := p.1.value n κ
    let b := (32:ℝ)^w.length * jitter n v g κ
    have hb : 0 ≤ b := by unfold b; positivity
    have h₁ : rms H (turn H A p.2 - R) ≤ 2*(rms H (A-R) + 80*b * |p.2|) := by
      apply le_trans (rms_triangle ha _ (turn H R p.2) _)
      rw [← turn_sub]
      apply mul_le_mul_of_nonneg_left (add_le_add (turn_le ha _ _) _) (by norm_num)
      simpa only [b,mul_assoc,H,R] using h.target_time w p.2
    have h₂ : rms H (B*R-target n v κ (p::w)) ≤ 52*b := by
      simpa only [H,R,B,b,mul_assoc] using h.target_step p w
    have h₃ : rms H (B * turn H A p.2 - B * R) ≤ 4 * rms H (turn H A p.2 - R) := by
      rw [← Matrix.mul_sub]
      exact rms_mul ha (h.value_norm _) _
    have he : rms H (A-R) ≤ 200*b*(1+duration w) := by
      simpa only [H,A,R,b,mul_assoc] using ih
    have hc : duration (p::w) = |p.2| + duration w := by simp [duration]
    rw [hc,List.length_cons,pow_succ]
    apply le_trans (rms_triangle ha _ (B*R) _)
    change 2*(rms H (B * turn H A p.2 - B * R) + rms H (B*R-target n v κ (p::w))) ≤ _
    rw [show (200:ℝ)*(32^w.length*32)*jitter n v g κ = 6400*b by unfold b; ring]
    linarith [mul_nonneg hb (duration_ge w),mul_nonneg hb (abs_nonneg p.2)]

end Zone

end Coupled

end Exciton
