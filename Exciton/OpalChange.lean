module

public import Exciton.OpalTranslate

/-! Use the exact change of density to implement a background displacement. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {φ : (E → ℝ) → ℝ} {U V T : E → ℂ} {q q' : ℂ}
open scoped ComplexConjugate

variable {P : E → ℂ} {α β γ ε τ η κ δ : ℝ}

variable {m₀ n₀ j₀ : ℕ} {l₀ : List E}

def changeOf (f : E → ℝ) (w x : E) := Real.exp (f x - f (x+w))

def shiftedCost (f : E → ℝ) (w : E) (U : E → ℂ) (x : E) :=
  (changeOf f w x : ℂ) * U (x+w)

omit [InnerProductSpace ℝ E] in
theorem change_pos (f : E → ℝ) (w x : E) : 0 < changeOf f w x := Real.exp_pos _

theorem Jet.change_quiet (j : Jet f g H D) (hg : Quiet g) (w : E) :
    Quiet (changeOf f w) := by
  obtain ⟨M,hm,hv⟩ := hg.limit
  refine ⟨fun x y => ?_,Real.exp (‖w‖*M),(Real.exp_pos _).le,fun x => ?_⟩
  · have he : Continuous (fun t : ℝ => f (x+t • y+w)) := by
      simpa only [add_right_comm x w] using j.val_cont (x+w) y
    exact ((j.val_cont x y).sub he).rexp
  rw [Real.norm_of_nonneg (change_pos ..).le,changeOf,Real.exp_le_exp]
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => f (x+t • w))
    (fun t => dot w (g (x+t • w))) zero_lt_one (j.val_cont _ _).continuousOn
    (fun t _ => j.value x w t)
  simp only [one_smul,zero_smul,add_zero,sub_zero,div_one] at hs
  have he := (neg_le_abs _).trans ((dot_abs w _).trans
    (mul_le_mul_of_nonneg_left (hv (x+s • w)) (norm_nonneg _)))
  linarith only [he,hs]

theorem Jet.change_trace (j : Jet f g H D) (hg : Quiet g) (w : E) :
    Traced (changeOf f w) (fun x => changeOf f w x • (g x-g (x+w))) := by
  have hh := j.change_quiet hg w
  refine ⟨hh,hh.times (hg.minus (hg.translate w)),fun x y s => ?_⟩
  have h₁ := j.value (x+w) y s
  simp only [add_right_comm x w] at h₁
  rw [map_smul,map_sub,smul_eq_mul]
  exact ((j.value x y s).fun_sub h₁).exp

def DualBound (W : E →ₗ[ℝ] E) (w : E) (K : ℝ) := ∀ v, |dot w v| ≤ K*‖W v‖

end Exciton.Glaze
