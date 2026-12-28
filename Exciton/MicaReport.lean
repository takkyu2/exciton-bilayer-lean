module

public import Exciton.MicaMean
public import Exciton.MicaColumn

/-! One normalized derivative formula for an entire block of orthogonal coordinates. -/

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

def inputTest (g : E → E) (r : E → ℝ) (b : E → E) (y x : E) :=
  dot y (b x) - r x * dot y (g x)

theorem Mild.reading [FiniteDimensional ℝ E] (j : Mild f g H D a) (hg : Quiet g)
    (hr : Traced r b) (y : E) :
    inputTest (force f g a) (watch f a r) (relay f g a r b) y =
      watch f a (inputTest g r b y) := by
  funext x
  rw [inputTest,relay,map_add,map_smul,smul_eq_mul,add_sub_cancel_right,
    j.watch_dot (hr.ripple hg)]
  simp only [Expect,ripple,watch,inputTest,map_sub,map_smul,smul_eq_mul]

variable [FiniteDimensional ℝ E]

theorem Ready.reading (h : Ready l K H) (j : Jet f g H (2*K)) (hg : Quiet g)
    (hr : Traced r b) (y x : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => examine l f r (x+t • y))
      (examine l f (inputTest g r b y) (x+s • y) +
        examine l f r (x+s • y) * examine l f (fun z => dot y (g z)) (x+s • y)) s := by
  induction l generalizing f g H r b with
  | nil =>
    simp only [examine,inputTest,sub_add_cancel]
    exact hr.slope x y s
  | cons a l ih =>
    obtain ⟨hm,h₁,h₂⟩ := h.head j
    have h₃ := ih h₁ h₂ (hm.force_quiet hg) (hm.traced hg hr)
    have he : (fun z => dot y (force f g a z)) = watch f a (fun z => dot y (g z)) :=
      funext fun z => hm.force_avg z _
    rw [hm.reading hg hr y,he] at h₃
    exact h₃

theorem Frame.report (hl : Frame l) (j : Jet f g H D) (hd : D ≤ 1/16)
    (hg : Quiet g) (hr : Traced r b) (y x : E) (s : ℝ) :
    let φ := survey l f (x+s • y)
    HasDerivAt (fun t : ℝ => examine l f r (x+t • y))
      (φ (fun z => dot y (b z)) -
        (φ (fun z => r z * dot y (g z)) - φ r * φ (fun z => dot y (g z)))) s := by
  intro φ
  have ht := hl.ready j hd
  have hj := j.enlarge (show D ≤ 2*(2*D) by linarith only [j.nn])
  have hm : Mean φ := (ht.survey hj).1 _
  rw [show ∀ u v w : ℝ, u-(v-w) = u-v+w by intros; ring,← hm.minus (hr.grad.test y) (hr.val.prod (hg.test y))]
  exact ht.reading hj hg hr y x s

end Exciton.Glaze
