module

public import Exciton.Exchange

/-! Uniform lower bound for any two prescribed complementary occupations at positive density of both species. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak Cold
variable {X E : Type} [DecidableEq X] [Fintype X] [Fintype E] {m : ℕ}
    {g : Net X E} {U β r h a p : ℝ} {D : ℕ} {x y u v : X}
variable {R : Mat (Sector X m)}

theorem vacant_self (m : ℕ) (x : X) : vacant m x x = 0 := by
  rw [vacant,Matrix.sub_mul,one_mul,number_sq,sub_self]

theorem vacant_sum (X : Type) [DecidableEq X] [Fintype X] (m : ℕ) :
    (∑ x : X, ∑ y : X, vacant m x y) =
    (((Fintype.card X:ℝ)-m)*m) • (1 : Mat (Fixed X m)) := by
  simp only [vacant,← Matrix.mul_sum,← Finset.smul_sum,sum_sub_distrib,number_sum,sum_const,
    card_univ,Matrix.mul_smul,mul_one]
  rw [← Complex.coe_smul]
  push_cast
  rw [mul_comm _ (m:ℂ),mul_smul,sub_smul]
  simp only [Nat.cast_smul_eq_nsmul]

theorem sampled (hz : 0 < R.trace.re) (hp : 0 < p)
    (hm : (Fintype.card X:ℝ)^2 * p ≤ ((Fintype.card X:ℝ)-m)*m)
    (x : X) :
    ∃ i j, i ≠ j ∧ p ≤ mixed R (vacant m i j) 1 := by
  let _ : Nonempty X := ⟨x⟩
  have hsum : ∑ i : X, ∑ j : X, mixed R (vacant m i j) 1 =
      ((Fintype.card X:ℝ)-m)*m := by
    have h : here (∑ i : X, ∑ j : X, vacant m i j) =
        ∑ i : X, ∑ j : X, here (vacant m i j) := by
      ext; simp [Matrix.sum_apply,here,cross,kroneckerMap_apply,Finset.sum_mul]
    rw [vacant_sum] at h
    have hs (t : ℝ) : here (t • (1 : Mat (Fixed X m))) = t • 1 := by
      rw [here,cross,smul_kronecker,← cross, cross_one]
    rw [hs] at h
    change (∑ i : X, ∑ j : X, (R * here (vacant m i j)).trace.re / R.trace.re) = _
    simp only [← sum_div,← Complex.re_sum,← trace_sum,← Matrix.mul_sum,← h,Matrix.mul_smul,
      mul_one,trace_smul,Complex.smul_re,smul_eq_mul,mul_div_cancel_right₀ _ hz.ne']
  by_contra! h
  have hu (i j : X) : mixed R (vacant m i j) 1 < p := by
    by_cases hij : i = j
    · subst j
      rw [vacant_self,mixed,show cross (0 : Mat (Fixed X m)) 1 = 0 by
          ext; simp [cross,kroneckerMap_apply],mul_zero,trace_zero,Complex.zero_re,zero_div]
      exact hp
    exact h i j hij
  have ht := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := X)) fun i _ =>
    Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := X)) fun j _ => hu i j
  rw [hsum] at ht
  simp only [sum_const,card_univ,nsmul_eq_mul] at ht
  linarith

theorem occupation (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hs : Sparse g univ D) (hw : ∀ e, |g.amp e| ≤ a) (ha : 0 ≤ a)
    (hu : 0 < U) (hb : 0 < β) (hp : 0 < p) (h : x ≠ y)
    (hf : (Fintype.card X:ℝ)^2 * p ≤ ((Fintype.card X:ℝ)-m)*m) :
    (p / Real.exp (price p β a U D))^2 ≤ score (heat g m U β 0 0) (vacant m x y) := by
  let _ := fixed_nonempty hm
  have hz := Z_pos g hm U β 0 0
  rw [Z] at hz
  obtain ⟨u,v,he,hl⟩ := sampled hz hp hf x
  have hk := exchange_pay hg hm hs hw ha hu hb hp h he hl
  have hn : Positive (heat g m U β 0 0) := by
    rw [physical hg]
    exact (regular hg hm hs hw ha hu hb le_rfl).pos
  have hj := hn.schwarz hz (vacant m x y) 1
  have hi : score (heat g m U β 0 0) 1 = 1 := by
    rw [score,mixed,cross_one,mul_one,div_self hz.ne']
  rw [hi,mul_one] at hj
  exact (pow_le_pow_left₀ (by positivity) hk 2).trans hj


end Spread

end Exciton
