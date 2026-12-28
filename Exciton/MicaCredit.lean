module

public import Exciton.MicaBalance

/-! Integrating out a unit direction preserves the quadratic lower bound. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable [FiniteDimensional ℝ E]

theorem Mild.bill_nonneg (j : Mild f g H D a) (hg : Quiet g) (hr : Traced r b)
    (hh : Quiet h) (ha : ‖a‖ = 1) (hy : dot a y = 0)
    (hl : ∀ x (u : ℝ), 0 ≤ bill H b h (y+u • a) x) (x : E) :
    0 ≤ bill (response j) (relay f g a r b) (reserve f a r h) y x := by
  rw [j.balance hg hr hh,sub_nonneg]
  have ht := j.joint hg hr y
  have hx := j.quiet_bill hr.grad hh y
  obtain ⟨K,hk,hK⟩ := hx.limit
  refine (j.tilted x).brascamp (j.post_tail x)
    (Slow.param.plus ((j.slow x a).test (dot a))) (j.tally_deriv x) (j.tally_mono x)
    (ht.val.slow x a) (ht.slope x a) (hx.cont x a) hk (fun _ => hK _) ?_
  intro t u
  rw [← j.tangent_bill ha hy]
  exact hl _ _

omit [FiniteDimensional ℝ E] in
theorem Mild.credit (j : Mild f g H D a) (hr : Quiet r) (hh : Quiet h) :
    reserve f a r (fun x => h x + r x * r x) =
      fun x => watch f a h x + watch f a r x * watch f a r x := by
  funext x
  have hp := j.post_tail x
  have he := expect_plus (hh.mean hp x a) ((hr.prod hr).mean hp x a)
  unfold reserve scatter
  simp only [watch,smul_eq_mul]
  unfold Expect at he ⊢
  rw [he]
  ring

end Exciton.Glaze
