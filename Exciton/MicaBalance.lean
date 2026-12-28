module

public import Exciton.MicaBill

/-! Exact variance accounting for one Gaussian direction. -/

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

theorem scatter_sum {u v : ℝ → ℝ} (hu : Joint p u u) (hv : Joint p v v)
    (h : Joint p u v) : scatter p (fun t => u t + v t) (fun t => u t + v t) =
      scatter p u u + 2*scatter p v u + scatter p v v := by
  have h' : FiniteMean p (fun t => v t * u t) := by simpa only [mul_comm] using h.prod
  simp only [scatter,add_mul,mul_add]
  rw [expect_plus (hu.prod.plus h') (h.prod.plus hv.prod),expect_plus hu.prod h',
    expect_plus h.prod hv.prod,expect_plus hu.first hv.first]
  have he : (fun t => v t * u t) = fun t => u t * v t := funext fun t => mul_comm ..
  rw [he]
  ring

theorem Quiet.mean (hr : Quiet r) (hp : Tail p) (x a : E) :
    FiniteMean p (fun t => r (x+t • a)) :=
  hp.integrable (hr.slow ..)

variable [FiniteDimensional ℝ E]

theorem Mild.balance (j : Mild f g H D a) (hg : Quiet g) (hr : Traced r b) (hh : Quiet h)
    (x y : E) :
    bill (response j) (relay f g a r b) (reserve f a r h) y x =
      watch f a (bill H b h y) x -
        scatter (post f a x) (fun t => joined g r y (x+t • a))
          (fun t => joined g r y (x+t • a)) := by
  have hp := j.post_tail x
  have hy := (hg.test y).slow x a
  have hx := hr.val.slow x a
  have he : watch f a (bill H b h y) x =
      ‖y‖^2 + Expect (post f a x) (fun t => dot y (H (x+t • a) y)) +
        2 * Expect (post f a x) (fun t => dot y (b (x+t • a))) + watch f a h x := by
    have h₁ := (j.posterior x).constant (‖y‖^2)
    have h₂ : FiniteMean (post f a x) (fun t => dot y (H (x+t • a) y)) :=
      hp.integrable ((j.slow_h x a y).test (dot y))
    have h₃ := (hr.grad.test y).mean hp x a
    change Expect (post f a x) (fun t => bill H b h y (x+t • a)) = _
    unfold bill
    simp only [← mul_comm _ (2:ℝ)]
    rw [expect_plus ((h₁.plus h₂).plus (h₃.scale 2)) (hh.mean hp x a),
      expect_plus (h₁.plus h₂) (h₃.scale 2),expect_plus h₁ h₂,
      (j.posterior _).expect_const,expect_scale]
    rfl
  rw [he,bill,reserve,j.hess_avg,j.relay_formula hg hr]
  unfold joined
  rw [scatter_sum (hp.joint hy hy) (hp.joint hx hx) (hp.joint hy hx)]
  ring

end Exciton.Glaze
