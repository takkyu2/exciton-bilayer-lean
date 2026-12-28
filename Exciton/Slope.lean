module

public import Exciton.FlowWard

/-! A unit disk controls the derivative of the current with no temperature loss. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {p : Bool}
    {K : Op (Mode X)} {z : Source} {β U : ℝ} {A B : E → ℝ} {w : ℂ} {l : E → ℂ}

theorem cauchy_quotient {f g : ℂ → ℂ} {c : ℝ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h₀ : f 0 = 0)
    (hn : ∀ w, ‖w‖ ≤ 1 → g w ≠ 0) (hs : ∀ w, ‖w‖ ≤ 1 → ‖f w‖ ≤ ‖g w‖ * c) :
    ‖deriv f 0‖ ≤ ‖g 0‖ * c := by
  have hd : DifferentiableOn ℂ (f/g) (Metric.closedBall 0 1) :=
    hf.differentiableOn.div hg.differentiableOn fun w hw => hn w (by simpa using hw)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1) (C := c)
    one_pos (hd.diffContOnCl_ball (Set.Subset.refl _)) (fun w hw => by
      have hw' : ‖w‖ ≤ 1 := (show ‖w‖ = 1 by simpa using hw).le
      rw [Pi.div_apply,norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn w hw')),mul_comm]
      exact hs w hw')
  have h := hn 0 (by simp)
  rw [deriv_div (hf 0) (hg 0) h,h₀,zero_mul,sub_zero,sq,
    mul_div_mul_right _ _ h,norm_div,div_one,div_le_iff₀ (norm_pos_iff.mpr h),mul_comm] at hc
  exact hc

theorem kernel_heat_diff (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ)
    (A B : E → ℝ) (β : ℝ) (z : Source) (l : E → ℂ) :
    Differentiable ℂ (fun w => exp (β • kernel d g Ω U A B w β z l)) := by
  apply Expansion.diff_exp.comp
  have h : Differentiable ℂ (fun v => model d g Ω U A B v l) :=
    fun v => (flow_deriv d g Ω U A B v l).differentiableAt
  exact (h.add_const _).const_smul β

theorem signal_diff (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ)
    (A B : E → ℝ) (β : ℝ) (z : Source) (l : E → ℂ) :
    Differentiable ℂ (signal d g Ω U A B β z l) := by
  have h := (Expansion.diff_trace (J := Space X)).comp
    ((kernel_heat_diff d g Ω U A B β z l).mul (flow_diff d g Ω A B l))
  exact h

theorem Sections.slope {n : ℕ} (he : Sections d g Ω A B n) (hs : Small g Ω U)
    (ha : ∀ i ∈ Ω, |A i| ≤ 1) (ha' : ∀ i ∈ Ω, |B i| ≤ 1)
    (hb : 2000 ≤ β) (hz : Strip β z) :
    ‖deriv (signal d g Ω U A B β z 1) 0‖ ≤
      ‖partition (shifted d (model d g Ω U 0 0 0 1) β z) β‖ * (Ω.card / 4^n) := by
  let D := fun w => partition (kernel d g Ω U A B w β z 1) β
  have hd : Differentiable ℂ D :=
    Expansion.diff_trace.comp (kernel_heat_diff d g Ω U A B β z 1)
  have hw (w : ℂ) (h : ‖w‖ ≤ 1) : Within Ω A B w 1 := ⟨ha,ha',h,fun i _ => limited_one i⟩
  have hz' : partition (shifted d (model d g Ω U 0 0 0 1) β z) β = D 0 := by
    dsimp only [D,kernel]
    rw [model_zero d g Ω U A B]
  rw [hz']
  exact cauchy_quotient (signal_diff d g Ω U A B β z 1) hd (signal_origin ..)
    (fun w h => (hs.control (hw w h) hb hz d).1)
    (fun w h => he.signal_le hs (hw w h) hb hz)

end Exciton.Cold
