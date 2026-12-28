module

public import Exciton.OddCooling
public import Exciton.RankOneLimit
public import Exciton.Current

/-! The first free-energy derivative as a trace against the normalized analytic heat. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Weak Magnet Filter Topology Metric
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β c : ℝ} {A B : E → ℝ} {z : ℂ}
open Expansion

def action (g : Net X E) (m : ℕ) (U : ℝ) (A B : E → ℝ) :=
  Weak.matrix g m U 1 A B

def force (g : Net X E) (m : ℕ) (A B : E → ℝ) (z : ℂ) := ∑ e, current g m 1 A B z e

theorem action_diff (g : Net X E) (m : ℕ) (U : ℝ) (A B : E → ℝ) :
    Differentiable ℂ (action g m U A B) := by
  unfold action Weak.matrix bond link phase
  fun_prop

theorem force_diff (g : Net X E) (m : ℕ) (A B : E → ℝ) :
    Differentiable ℂ (force g m A B) :=
  Differentiable.fun_sum fun e _ => current_diff g m 1 A B e

def forceRatio (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) (z : ℂ) :=
  -(normal (exp (β • action g m U A B z)) * force g m A B z).trace

theorem action_zero (hg : Proper g) (m : ℕ) (U : ℝ) (A B : E → ℝ) :
    action g m U A B 0 = -(H g m U 0 0) := by
  simpa [action] using matrix_real hg m U 1 A B 0

theorem ratio_real (hg : Proper g) (hm : m ≤ Fintype.card X) (U : ℝ) (hb : 0 < β)
    (A B : E → ℝ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => free g m U β (x • A) (x • B))
      (forceRatio g m U β A B s).re s := by
  have he : exp (β • action g m U A B s) = heat g m U β (s • A) (s • B) := by
    rw [action,matrix_real hg,smul_smul,mul_neg,mul_one]; rfl
  have hr : currentSum g m U β A B s =
      β • (heat g m U β (s • A) (s • B) * force g m A B s).trace := by
    rw [currentSum,matrix_real hg,← trace_smul,← Matrix.mul_smul]
    simp only [current,force,heat,Finset.smul_sum,one_smul]
  apply (((currentSum_real hg m U β A B s).log (Z_pos g hm ..).ne').neg.div_const β).congr_deriv
  rw [hr,Complex.smul_re,smul_eq_mul,forceRatio,he,normal,Matrix.smul_mul,
    trace_smul,smul_eq_mul,← div_eq_inv_mul,heat_trace,Complex.neg_re,Complex.div_ofReal_re]
  field_simp

theorem ratio_diff (hz : (exp (β • action g m U A B z)).trace ≠ 0) :
    DifferentiableAt ℂ (forceRatio g m U β A B) z := by
  have ha : Differentiable ℂ (fun z => exp (β • action g m U A B z)) := (diff_exp.comp ((action_diff g m U A B).const_smul β))
  have ht := (diff_trace (J:=Sector X m)).comp ha
  have hh := (ht z).inv hz
  exact ((diff_trace (J:=Sector X m)).differentiableAt.comp z
    ((hh.smul (ha z)).mul (force_diff g m A B z))).neg

end EdgeLimit

end Exciton
