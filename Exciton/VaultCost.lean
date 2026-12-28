module

public import Exciton.VaultMove

/-! Finite mixed differences of a minimum with a common scalar source. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {K : I → I → ℝ}
    {F : ℝ → (I → ℝ) → ℝ} {M D : ℝ} {x y u v : ℝ} {A : I → ℝ} {i j : I}

namespace Basin
variable (h : Basin F K M D)
include h

theorem cap (A : I → ℝ) (i j : I) (huv : |u| ≤ |v|) :
    diff h.low (A+Pi.single j v) (Pi.single i u) - diff h.low A (Pi.single i u) ≤
      (K i j + 16*D^2/M) * |u| * |v| := by
  let B := A+Pi.single j v
  let C := A+Pi.single i u
  let x := h.site C
  let y := h.site B
  have hp := h.pos
  have hn := h.nonneg
  have hxy : |y-x| ≤ 8*D/M*|v| + 8*D/M*|v| := by
    refine (abs_sub_le y (h.site A) x).trans (add_le_add (h.move A j v) ?_)
    rw [abs_sub_comm]
    exact (h.move A i u).trans (mul_le_mul_of_nonneg_left huv (by positivity))
  have ht := (abs_le.mp ((h.flat y (h.small B)).all A i j u v)).2
  have hh := (abs_le.mp (h.mixed x y (h.small C) (h.small B) A i u)).2.trans
    (mul_le_mul_of_nonneg_left hxy (by positivity))
  have he : (K i j + 16*D^2/M) * |u| * |v| =
      K i j * |u| * |v| + D*|u| * (8*D/M*|v| + 8*D/M*|v|) := by ring
  rw [he]
  refine (sub_le_sub (h.upper B i u) (h.lower A i u)).trans ?_
  refine le_trans ?_ (add_le_add ht hh)
  change diff (F y) B (Pi.single i u) - diff (F x) A (Pi.single i u) ≤ _
  unfold B
  exact le_of_eq (by ring)

theorem cap_abs (A : I → ℝ) (i j : I) (huv : |u| ≤ |v|) :
    |diff h.low (A+Pi.single j v) (Pi.single i u) - diff h.low A (Pi.single i u)| ≤
      (K i j + 16*D^2/M) * |u| * |v| := by
  refine abs_le.mpr ⟨?_,h.cap A i j huv⟩
  have hh := h.cap (A+Pi.single j v) i j (v:=-v) (u:=u) (by simpa)
  rw [Pi.single_neg,← sub_eq_add_neg,add_sub_cancel_right,abs_neg] at hh
  linarith

theorem low_flat (hs : ∀ i j, K i j = K j i) :
    FlatBound h.low (fun i j => K i j + 16*D^2/M) := by
  intro A i j u v _ _
  rcases le_total |u| |v| with hh|hh
  · exact h.cap_abs A i j hh
  dsimp only
  rw [diff_swap,hs,mul_right_comm]
  exact h.cap_abs A j i hh

theorem same {B : I → ℝ} (hh : ∀ x, |x| ≤ 1/4 → F x A = F x B) :
    h.low A = h.low B := by
  have hi := h.below A (h.small B)
  have hj := h.below B (h.small A)
  rw [hh _ (h.small B)] at hi
  rw [← hh _ (h.small A)] at hj
  exact le_antisymm hi hj

end Basin

end Knots

end Exciton
