module

public import Exciton.Window
public import Exciton.Variance
public import Exciton.Unwind

/-! Explicit size-independent temperature threshold for the interacting array. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak Torus Torus.Plateau
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h U β : ℝ} {z : Source}
open scoped ComplexOrder

def threshold (q : ℕ) : ℝ := 1000000000 * q

theorem threshold_le (q : ℕ) [NeZero q] : 1000000000 ≤ threshold q := by
  unfold threshold
  linarith [show (1:ℝ) ≤ q by exact_mod_cast NeZero.pos q]

theorem array_window (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (N : ι → ℕ) [∀ i, NeZero (N i)] (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale) (hb : threshold q ≤ β) :
    Window (qsum (pairing a ha N).pairs) (weights (bare a ha N h U) β) β
      (4 * Fintype.card (Box (period a q) N)) := by
  let d := (pairing a ha N).pairs
  have hs := small_array a ha N hi hh hu
  have ht := (threshold_le q).trans hb
  have hβ : 2000 ≤ β := by linarith
  have hm : (bare a ha N h U).IsHermitian := model_adj _ _ _ _ _ _
  refine ⟨⟨by positivity,fun _ => (exp_positive (herm_real hm β)).diag_pos,
    fun _ hz => (source_bounds hs hβ hz d).1,fun _ hz => (source_bounds hs hβ hz d).2,
    fun _ hy => no_winding hs hβ hy d⟩,ht,?_⟩
  intro b s u
  have he : 4 * (Fintype.card (Box (period a q) N):ℝ) =
      8*q*Fintype.card (Point N) := by
    rw [card_box,period_prod,card_point]
    push_cast
    ring
  have h₁ := face_variance_scale (Nat.cast_nonneg (α := ℝ) (Fintype.card (Point N)))
    (r := q) hb (by exact_mod_cast NeZero.pos q)
  rw [he]
  refine (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans ?_
  apply le_trans _ (array_variance a hp hpq ha N hi hh hu hβ b s u)
  unfold damping
  exact le_of_eq (by ring)

end Exciton.Cold
