module

public import Exciton.FlintChord

/-! Exact transport of a scalar covariance entry and its accompanying row. -/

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

def adjust (f : E → ℝ) (a : E) (r h k : E → ℝ) (x : E) :=
  watch f a (fun z => k z - r z*h z) x + watch f a r x * watch f a h x

theorem scatter_add_right {u v w : ℝ → ℝ} (hu : Joint p u v) (hv : Joint p u w) :
    scatter p u (fun t => v t+w t) = scatter p u v + scatter p u w := by
  simp only [scatter,mul_add]
  rw [expect_plus hu.prod hv.prod,expect_plus hu.second hv.second]
  ring

theorem Mild.adjust_exp (j : Mild f g H D a) (hr : Quiet r) (hh : Quiet h) (hk : Quiet k) (x : E) :
    adjust f a r h k x =
      Expect (post f a x) (fun t => k (x+t • a)) -
      scatter (post f a x) (fun t => r (x+t • a)) (fun t => h (x+t • a)) := by
  rw [adjust,(j.mean x).minus hk (hr.prod hh)]
  simp only [watch,scatter,Expect,smul_eq_mul]
  ring

variable [FiniteDimensional ℝ E]

theorem Mild.adjust_quiet (j : Mild f g H D a) (hr : Quiet r) (hh : Quiet h) (hk : Quiet k) :
    Quiet (adjust f a r h k) :=
  (j.quiet (hk.minus (hr.prod hh))).plus ((j.quiet hr).prod (j.quiet hh))

theorem Mild.adjust_row (j : Mild f g H D a) (hg : Quiet g)
    (hr : Quiet r) (hh : Traced h b') (hk : Quiet k) (x y : E) :
    joined (relay f g a h b') (adjust f a r h k) y x =
      Expect (post f a x) (fun t => joined b' k y (x+t • a)) -
      scatter (post f a x) (fun t => joined g r y (x+t • a)) (fun t => h (x+t • a)) := by
  have hp := j.post_tail x
  rw [joined,j.relay_formula hg hh,j.adjust_exp hr hh.val hk x,scatter_swap _ (fun t => joined g r y (x+t • a))]
  unfold joined
  rw [scatter_add_right (hp.joint (hh.val.slow x a) ((hg.test y).slow x a))
    (hp.joint (hh.val.slow x a) (hr.slow x a)),
    expect_plus ((hh.grad.test y).mean hp x a) (hk.mean hp x a),
    scatter_swap _ (fun t => r (x+t • a))]
  ring

end Exciton.Glaze
