module

public import Exciton.FocalBound

/-! Exchange reduction on a chosen set. The remainder is charged only to the chosen links. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {E : Type} [Fintype E] {R V F : E → Mat I}
variable [DecidableEq E] {N : E → Finset E} {Δ : ℕ} {T : Finset E} {e : E}
open scoped MatrixOrder
variable {P₀ H₀ : E → Mat I} {γ : ℝ}


def capOne (a b : ℝ) (Δ : ℕ) := b + 3*(Δ*(2*a*b))
def capThree (a b : ℝ) (Δ : ℕ) := turnCap a b Δ + Δ*(3*(Δ*(2*a*b)))

namespace Parts
variable (h : Parts A H₀ P₀ V N Δ γ b)

def hybrid (h : Parts A H₀ P₀ V N Δ γ b) (T : Finset E) (t : ℝ) :=
  A + t • (∑ i ∉ T, V i) + t^2 • ∑ i ∈ T, h.effective i

include h

theorem focal [Nonempty I] (hc : T.card ≤ Δ) (ht : |t| ≤ 1)
    (hr : |t| * (Δ*(2*b/γ)) ≤ 1) :
    Guard (actBy (t • ∑ i ∈ T, h.generator i) (A + t • ∑ i, V i) - h.hybrid T t)
      ((capOne (2*b/γ) b Δ * |t|) • ∑ i ∈ T, (1-P₀ i) +
        (capThree (2*b/γ) b Δ * |t|^3) • (1:Mat I)) := by
  let a := 2*b/γ
  have ha : 0 ≤ a := h.bounds.nonneg
  have hb := h.size
  have hv := Virtual.cubic A (∑ j, V j)
    ((mul_le_mul_of_nonneg_left (h.patch_norm hc) (abs_nonneg _)).trans hr)
  rw [focus_first,focus_second] at hv
  have h₀ := Guard.norm (hv.trans (mul_le_mul_of_nonneg_right (h.patch_tail hc) (by positivity)))
  have h₁ (i : E) : Guard (first A h.generator V i) (b • (1-P₀ i)) := by
    rw [h.leading]
    exact (h.well i).cut.flip.high (h.bounded i)
  have h₂ := (Guard.sum T (fun i _ => h₁ i)).scale t
  rw [← smul_sum,smul_smul] at h₂
  let C := 3*(Δ*(2*a*b))
  have h₃ (i : E) (hi : i ∈ T) :
      Guard (t^2 • (region T A h.generator V i - h.effective i))
        ((C*|t|) • (1-P₀ i) + (C*|t|^3) • (1:Mat I)) := by
    have he := (h.well i).cut.mixed_cost (h.region_norm T i) ht
    rwa [h.region_low hi] at he
  have h₄ := Guard.sum T h₃
  rw [← smul_sum,sum_sub_distrib,sum_add_distrib,← smul_sum,sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul] at h₄
  have h₅ := h₄.expand (add_le_add le_rfl (smul_le_smul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ Δ by exact_mod_cast hc)
      (show 0 ≤ C * |t|^3 by unfold C; positivity)) (show (0:Mat I) ≤ 1 by exact zero_le_one)))
  convert h₀.add (h₂.add h₅) using 1
  · unfold hybrid; rw [smul_sub,smul_add]; abel
  · unfold capOne capThree C a; module

end Parts

end Circuit

end Exciton
