module

public import Exciton.TrailRows

/-! An even extension preserves mixed bounds and gives a quadratic estimate at the origin. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}

def evenPart (F : (I → ℝ) → ℝ) (x : I → ℝ) := (F x+F (-x))/2

omit [Fintype I] [DecidableEq I] in
theorem evenPart_neg (F : (I → ℝ) → ℝ) (x : I → ℝ) :
    evenPart F (-x) = evenPart F x := by rw [evenPart,evenPart,neg_neg,add_comm]

omit [Fintype I] in
theorem FlatBound.evenPart (h : FlatBound F K) : FlatBound (Knots.evenPart F) K := by
  intro x i j u v hu hv
  have ha := h x i j u v hu hv
  have hb := h.all (-x) i j (-u) (-v)
  rw [abs_neg,abs_neg,Pi.single_neg,Pi.single_neg] at hb
  have he : diff (Knots.evenPart F) (x+Pi.single j v) (Pi.single i u) -
        diff (Knots.evenPart F) x (Pi.single i u) =
      ((diff F (x+Pi.single j v) (Pi.single i u) - diff F x (Pi.single i u)) +
      (diff F (-x+ -Pi.single j v) (-Pi.single i u) - diff F (-x) (-Pi.single i u)))/2 := by
    simp only [diff,Knots.evenPart,neg_add]
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (abs_add_le ..).trans ((add_le_add ha hb).trans_eq (by ring))

omit [Fintype I] in
theorem shift_evenPart (h : ∀ x i, F (x+Pi.single i c) = F x) (x : I → ℝ) (i : I) :
    evenPart F (x+Pi.single i c) = evenPart F x := by
  have he := h (-x-Pi.single i c) i
  rw [sub_add_cancel] at he
  rw [evenPart,evenPart,h,neg_add,← sub_eq_add_neg,← he]

theorem FlatBound.at_zero (h : FlatBound F K) (he : ∀ x, F (-x) = F x)
    (hn : ∀ i j, 0 ≤ K i j) (hr : ∀ i, ∑ j, K i j ≤ c)
    (hc : ∀ j, ∑ i, K i j ≤ c) (u : I → ℝ) :
    |F u-F 0| ≤ c/2 * ∑ i, (u i)^2 := by
  have hh := (h.bilinear (-u) u u).trans (weighted_bound hn hr hc)
  rw [diff,diff,neg_add_cancel,zero_add,he] at hh
  rw [abs_le] at hh ⊢
  constructor <;> linarith

end Knots

end Exciton
