module

public import Exciton.MarkError

/-! Control the canonical exciton correlation by its spin-model value at finite hopping. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {V : Major X Y} {δ β b t θ : ℝ} {r : ℕ}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype E] [Fintype R] in
theorem across_zero : (across 0 : Wires X Y E R → ℝ) = 0 := by
  ext (i | i | i) <;> rfl

theorem marked_in (hr : r ≤ Fintype.card (X ⊕ Y)) (g : Net X E) (f : Net Y R)
    (C : Matrix X Y ℂ) (U β t a : ℝ) (x : X) (y : Y) :
    (a • heat (joinedNet g f C t) r U β 0 0).trace *
      G (joinedNet g f C t) r U β 0 (.inl x) (.inr y) =
      (a • heat (joinedNet g f C t) r U β 0 0 * marker r x y).trace := by
  have hn : (Z (joinedNet g f C t) r U β 0 0 : ℂ) ≠ 0 := by
    exact_mod_cast (Z_pos _ hr ..).ne'
  rw [G,Matrix.smul_mul,trace_smul,trace_smul,heat_trace,smul_mul_assoc,
    mul_div_cancel₀ _ hn,marker]

set_option maxHeartbeats 800000 in
theorem num_error (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card < L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card < O'.card)
    (hc : Aligned L O' C δ)
    (ht : |t| ≤ localRadius h k L O' C (phase 0)) (hβ : 0 < β) (hb : 0 < b) (he : β*t^2 = b)
    (hr : r ≤ Fintype.card (X ⊕ Y)) (x : X) (y : Y) :
    ‖spinZ h k L O' C δ 0 b r * G (joinedNet g f C t) r U β 0 (.inl x) (.inr y)
      - spinNum h k hx hy C δ b r x y‖ ≤
        markLoss (marker r x y) * (localSlope h k L O' C (phase 0) b * |t|) := by
  obtain ⟨V,hv⟩ := reorder_exists X Y
  have hq := canonical_contact h hs hx.le k ks hy.le hc hv ht hβ hb he r
  rw [across_zero,neg_zero] at hq
  rw [← sector_trace h hs hx.le k ks hy.le hv,← sector_num h hs k ks hx hy hv]
  exact (trace_cost (G_le_one _ hr ..) (marked_in hr ..) _).trans
    (mul_le_mul_of_nonneg_left hq (markLoss_nonneg _))


end Virtual

end Exciton
