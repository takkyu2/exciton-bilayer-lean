module

public import Exciton.PartsBounds

/-! Absorb the high-sector part into the actual local energy, before restricting particle numbers. -/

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
variable {N : E → Finset E} {Δ : ℕ} {T : Finset E} {e : E}
open scoped MatrixOrder
variable {P₀ H₀ : E → Mat I} {γ : ℝ}

def fraction (b γ d : ℝ) (Δ : ℕ) (t : ℝ) :=
  premium (2*b/γ) b Δ * |t| * (d/γ)

def remainder (b γ : ℝ) (Δ : ℕ) (t : ℝ) :=
  overhead (2*b/γ) b Δ*|t|^3

namespace Parts

variable (h : Parts A H₀ P₀ V N Δ γ b)
include h

theorem defect_bound (hd : ∑ e, H₀ e ≤ d • A) : defects P₀ ≤ (d/γ) • A := by
  have he := (sum_le_sum (s:=univ) fun i _ => (h.well i).gap).trans hd
  rw [← smul_sum] at he
  have ht := smul_le_smul_of_nonneg_left he (inv_nonneg.mpr h.positive.le)
  rwa [smul_smul,inv_mul_cancel₀ h.positive.ne',one_smul,smul_smul,inv_mul_eq_div] at ht

theorem energy [DecidableEq E] (hd : ∑ e, H₀ e ≤ d • A)
    (ht : |t| ≤ 1) (hr : 2*(2*b/γ)*Δ*|t| ≤ 1/2) :
    Guard (converted A h.generator V t - (A + t^2 • ∑ e, h.effective e))
      (fraction b γ d Δ t • A + (Fintype.card E * remainder b γ Δ t) • (1:Mat I)) := by
  refine (h.guard ht hr).expand (add_le_add ?_ le_rfl)
  rw [fraction,← smul_smul _ _ A]
  have hb := h.size
  have hg := h.positive
  exact smul_le_smul_of_nonneg_left (h.defect_bound hd) (show 0 ≤ premium (2*b/γ) b Δ * |t| by unfold premium; positivity)

omit [Fintype E] in
theorem effective_adj (hv : ∀ i, (V i).IsHermitian) (i : E) :
    (h.effective i).IsHermitian := by
  simp only [IsHermitian,effective,conjTranspose_neg,conjTranspose_mul,
    (h.well i).cut.adj.eq,(hv i).eq,(green_hermitian _).eq,Matrix.mul_assoc]

theorem converted_adj (hv : ∀ i, (V i).IsHermitian) (t : ℝ) :
    (converted A h.generator V t).IsHermitian := by
  have he : (∑ i, h.generator i)ᴴ = -(∑ i, h.generator i) := by
    rw [conjTranspose_sum,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => (h.well i).pivot_skew (hv i)
  have hf : (∑ i, V i)ᴴ = ∑ i, V i := by
    rw [conjTranspose_sum]; exact sum_congr rfl fun i _ => (hv i).eq
  simp only [IsHermitian,converted,actBy,conjTranspose_mul,← Matrix.exp_conjTranspose,
    conjTranspose_neg,conjTranspose_smul,conjTranspose_add,star_trivial,he,hf,h.adj.eq,
    smul_neg,neg_neg,Matrix.mul_assoc]

end Parts


end Circuit

end Exciton
