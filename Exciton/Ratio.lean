module

public import Exciton.Cuts
public import Exciton.OrbitalWard
public import Exciton.Activity

/-! Schwarz estimates with a moving, nonvanishing thermal denominator. -/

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

def kernel (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ) (A B : E → ℝ)
    (w : ℂ) (β : ℝ) (z : Source) (l : E → ℂ) :=
  shifted d (model d g Ω U A B w l) β z

def EntireLinks {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (f : (E → ℂ) → Y) :=
  ∀ m : ℂ → E → ℂ, (∀ e, Differentiable ℂ fun z => m z e) →
    Differentiable ℂ fun z => f (m z)

theorem kernel_entire (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ) (A B : E → ℝ)
    (w : ℂ) (β : ℝ) (z : Source) : EntireLinks (kernel d g Ω U A B w β z) := by
  intro m hm
  unfold kernel shifted model drive
  refine Differentiable.add (.add (differentiable_const _) (.sub ?_ (differentiable_const _)))
    (differentiable_const _)
  exact Differentiable.fun_sum fun i _ => (hm i).smul (differentiable_const _)

variable {W : (E → ℂ) → Op (Mode X)} {F : (E → ℂ) → ℂ} {c : ℝ} {a : E → ℕ} {n : ℕ}

theorem EntireLinks.heat (hw : EntireLinks W) (t : ℝ) :
    EntireLinks (fun l => exp (t • W l)) := by
  intro m hm
  apply Expansion.diff_exp.comp
  exact (hw m hm).const_smul t

theorem EntireLinks.partition (hw : EntireLinks W) (β : ℝ) :
    EntireLinks (fun l => Cold.partition (W l) β) :=
  fun m hm => Expansion.diff_trace.comp (hw.heat β m hm)

theorem EntireLinks.observable (hw : EntireLinks W) {L : (E → ℂ) → Op (Mode X)}
    (hL : EntireLinks L) (β : ℝ) :
    EntireLinks (fun l => (exp (β • W l) * L l).trace) := by
  intro m hm
  have h := (Expansion.diff_trace (J := Space X)).comp ((hw.heat β m hm).mul (hL m hm))
  exact h

structure Control (W : (E → ℂ) → Op (Mode X)) (β : ℝ) : Prop where
  analytic : EntireLinks W
  bounds : ∀ l, Limited l → partition (W l) β ≠ 0 ∧ Envelope (W l) β ‖partition (W l) β‖

theorem Small.family (hs : Small g Ω U) (ha : Within Ω A B w 1) (hb : 2000 ≤ β)
    (hz : Strip β z) (d : Pairing X) : Control (kernel d g Ω U A B w β z) β :=
  ⟨kernel_entire d g Ω U A B w β z,fun _ hl =>
    hs.control ⟨ha.1,ha.2.1,ha.2.2.1,fun i _ => hl i⟩ hb hz d⟩

theorem Control.regular (hw : Control W β) (hf : EntireLinks F) :
    Regular fun l => F l / partition (W l) β := by
  intro m hm hl
  exact (hf m hm).differentiableOn.div (hw.analytic.partition β m hm).differentiableOn
    (fun t ht => (hw.bounds _ (hl t (by simpa using (Metric.ball_subset_closedBall ht)))).1)

theorem Control.cut (hw : Control W β) (hf : EntireLinks F)
    (hc : ∀ l, Limited l → ‖F l‖ ≤ ‖partition (W l) β‖ * c)
    (hz : ∀ i < n, ∀ l, Limited l → (∀ e, a e = i → l e = 0) → F l = 0) :
    ‖F 1‖ ≤ ‖partition (W 1) β‖ * (c / 4^n) := by
  have h := cuts (a := a) (n := n) (c := c) (hw.regular hf)
    (fun l hl => by
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hw.bounds l hl).1),mul_comm]
      exact hc l hl) (fun i hi l hl he => by rw [hz i hi l hl he,zero_div])
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hw.bounds _ limited_one).1),mul_comm] at h
  exact h

end Exciton.Cold
