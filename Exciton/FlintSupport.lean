module

public import Exciton.FlintBalance

/-! A supporting functional on the vector and scalar responses. -/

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

variable {k : E → ℝ} {b' : E → E}

variable [FiniteDimensional ℝ E]

theorem Mild.adjust_support (j : Mild f g H D a) (hg : Quiet g)
    (hr : Traced r b) (hh : Traced h b') (hk : Quiet k) (x y : E) (T : E →ₗ[ℝ] ℝ) :
    T (augment (response j) (relay f g a r b) x y) +
      joined (relay f g a h b') (adjust f a r h k) y x =
      Expect (post f a x) (fun t => T (coupled H b y (x+t • a)) + joined b' k y (x+t • a)) -
      scatter (post f a x) (fun t => joined g r y (x+t • a))
        (fun t => T (g (x+t • a))+h (x+t • a)) := by
  have hp := j.post_tail x
  have hj := j.joint hg hr y
  have hv := hj.val.slow x a
  have ht : Quiet (joined b' k y) := (hh.grad.test y).plus hk
  rw [augment,← j.joint_relay hg hr,j.relay_formula hg hj,j.adjust_row hg hr.val hh hk,
    expect_plus (hp.integrable ((hj.grad.slow x a).test T)) (ht.mean hp x a),
    scatter_add_right (hp.joint hv ((hg.slow x a).test T)) (hp.joint hv (hh.val.slow x a))]
  ring

end Exciton.Glaze
