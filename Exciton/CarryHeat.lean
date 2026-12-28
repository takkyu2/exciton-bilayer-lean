module

public import Exciton.Carry

/-! Adding arbitrary cone insertions to a generator and retaining a prescribed ordered product. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Kraus

open Spread Filter Topology
open scoped ComplexConjugate Kronecker ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
    {R S T A B : Mat (I × I)} {a b : ℝ} {z : ℂ}

theorem Carrier.term (h : Carrier A) (n : ℕ) :
    Carrier (exp A - (n.factorial:ℝ)⁻¹ • A^n) := by
  let f := fun k : ℕ => (k.factorial:ℝ)⁻¹ • A^k
  have hs : HasSum f (exp A) := by
    simpa only [expSeries_apply_eq] using expSeries_hasSum_exp (𝕂:=ℝ) A
  have hl : Tendsto (fun s : Finset ℕ => ∑ k ∈ s, f k) atTop (𝓝 (exp A)) := hs
  apply limit (hl.sub_const (f n))
  filter_upwards [eventually_ge_atTop ({n} : Finset ℕ)] with s hns
  rw [← sum_erase_eq_sub (hns (mem_singleton_self _))]
  exact all fun k _ => (h.pow k).scale (by positivity)

theorem Carrier.exponential (h : Carrier A) : Carrier (exp A) := by
  simpa using (h.term 0).add initial

theorem plus [Nonempty I] (h : Spread.channel S) (g : Carrier T) :
    Spread.channel (S+T) := by
  intro R f a ha
  rw [smul_add]
  refine limit (product_exp (a • S) (a • T)) (.of_forall fun k => ?_) _ f
  simp only [smul_smul]
  have hn : 0 ≤ dt k*a := mul_nonneg (by unfold dt; positivity) ha
  exact ((heat h hn).mul (g.scale hn).exponential).pow k

theorem compare (h : Spread.channel S) (g : Spread.channel T)
    (he : Carrier (S-T)) (f : Carrier A) :
    (exp T * A).trace.re ≤ (exp S * A).trace.re := by
  have hd (s : ℝ) := two_left S T 1 A s
  have hn := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' := interior_subset hx
      rw [(hd x).deriv,mul_one,one_mul]
      exact ((((heat h hx'.1).mul he).mul (heat g (sub_nonneg.mpr hx'.2))).mul f).tr)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [Spread.two,bridge] using hn

theorem pick (h : Spread.channel S) (g : Carrier T) (e : Commute S T)
    (f : Carrier A) (n : ℕ) (hB : Carrier (T^n-B)) :
    (n.factorial:ℝ)⁻¹ * (exp S * B * A).trace.re ≤ (exp (S+T) * A).trace.re := by
  have hp := ((hot h).mul ((g.term n).add (hB.scale
    (show 0 ≤ (n.factorial:ℝ)⁻¹ from by positivity)))).mul f
  rw [smul_sub,sub_add_sub_cancel] at hp
  have ht := hp.tr
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,
    trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul] at ht
  rw [Matrix.exp_add_of_commute _ _ e]
  exact sub_nonneg.mp ht

end Kraus

end Exciton
