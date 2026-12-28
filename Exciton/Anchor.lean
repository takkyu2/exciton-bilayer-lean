module

public import Exciton.Carve
public import Exciton.Winding

/-! Zero winding in both number variables, initialized by the exact product of the uncoupled orbital weights. -/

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
open Complex

def gas (d : Pairing X) (β s : ℝ) (T : Space X) : ℂ :=
  (s:ℂ)^T.card * cexp (-(β * (energy d T:ℂ)))

def single (d : Pairing X) (β : ℝ) (z : Source) (u : Mode X) : ℂ :=
  cexp (couple z (ch d u) - β * (cost d u.1:ℂ))

theorem gas_product (d : Pairing X) (β s : ℝ) (z : Source) :
    series (qsum d) (gas d β s) z = ∏ u, (1 + (s:ℂ) * single d β z u) := by
  rw [prod_one_add,powerset_univ,series]
  refine sum_congr rfl fun T _ => ?_
  simp only [gas,single,prod_mul_distrib,prod_const,← Complex.exp_sum,couple_sum,energy,
    sum_sub_distrib,← Finset.mul_sum,Nat.cast_sum]
  rw [mul_left_comm,← Complex.exp_add,sub_eq_add_neg]

omit [Fintype X] in
theorem single_inside (hb : 0 < β) (hz : Strip β z) (d : Pairing X) (u : Mode X) :
    ‖single d β z u‖ < 1 := by
  have h : (1:ℝ) ≤ cost d u.1 := by unfold cost; split_ifs <;> norm_num
  have hc : (couple z (ch d u)).re ≤ 99*β/100 := by
    have ht := abs_le.mp (hz u.2)
    unfold ch
    split
    · rw [couple_tag]; exact ht.2
    rw [couple_neg,couple_tag,Complex.neg_re]; linarith
  rw [single,Complex.norm_exp,Real.exp_lt_one_iff,Complex.sub_re,Complex.re_ofReal_mul,
    Complex.natCast_re]
  nlinarith

theorem gas_zero_free (hb : 0 < β) (hz : Strip β z) (d : Pairing X) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) : series (qsum d) (gas d β s) z ≠ 0 := by
  rw [gas_product]
  apply prod_ne_zero_iff.mpr
  intro i _
  have hl : ‖(s:ℂ) * single d β z i‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (single_inside hb hz d i)
  intro h
  rw [eq_neg_of_add_eq_zero_right h,norm_neg,norm_one] at hl
  exact lt_irrefl _ hl

theorem gas_weights (d : Pairing X) (β : ℝ) : gas d β 1 = weights (freeGen d) β := by
  funext T
  simp [gas,weights,freeGen,← diagonal_smul,exp_entries,Complex.real_smul]

theorem gas_empty (d : Pairing X) (β : ℝ) (b : Bool) (z : Source) :
    total (qsum d) (gas d β 0) b z = 0 := by
  refine sum_eq_zero fun T _ => ?_
  by_cases he : T = ∅
  · subst T
    cases b <;> simp [component,qsum,Orbital.read]
  simp [gas,he]

theorem strip_line {y : ℂ} (hb : 0 ≤ β) (hy : |y.re| ≤ 99*β/100) (b : Bool) (t : ℝ) :
    Strip β (axes b (posLine 0 t) y) := by
  apply strip_axes b _ hy
  rw [line_re,abs_zero]
  positivity

theorem anchor (d : Pairing X) (hb : 0 < β) {y : ℂ} (hy : |y.re| ≤ 99*β/100) (b : Bool) :
    contourMean (qsum d) (weights (freeGen d) β) b y = 0 := by
  rw [← gas_weights,← contour_invariant (gas d β)
    (fun T => by unfold gas; fun_prop)
    (fun _ hs t => gas_zero_free hb (strip_line hb.le hy b t) d hs)]
  simp [contourMean,mean,gas_empty]

end Exciton.Cold
