module

public import Exciton.CrestShell

/-! Averaging each real source estimate over the exterior angle. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}

open Glide
variable {G : ℂ → (I → ℝ) → ℝ} {l : I → I → ℕ} {i : I} {k : ℕ}
   {ρ ξ η : ℝ}

def withLayer (G : ℂ → (I → ℝ) → ℝ) (l : I → I → ℕ) (i : I) (S : Finset I)
    (k : ℕ) (z : ℝ) := layerAt (G z) l i S k

structure Round (G : ℂ → (I → ℝ) → ℝ) (l : I → I → ℕ) (i : I)
    (S : Finset I) (k : ℕ) (c : ℝ) : Prop where
  regular : ∀ z : ℝ, |z| ≤ 2 → Regular (G z)
  inside : ∀ a, Shell c (fun z t => annulus (G z) l i S k t a)

theorem avg_double {f g p q : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : Continuous p) (hq : Continuous q) :
    circleAvg (fun a => f a-g a) - circleAvg (fun a => p a-q a) =
      circleAvg (fun a => (f a-g a)-(p a-q a)) :=
  (avg_sub (hf.sub hg) (hp.sub hq)).symm

namespace Round
variable (h : Round G l i S k c)
include h

omit [Fintype I] in
theorem lip (hξ : |ξ| ≤ 1/4) (hη : |η| ≤ 1/4) (t : I → ℝ) :
    |withLayer G l i S k η t - withLayer G l i S k ξ t| ≤ 8*c*|η-ξ| := by
  have hx := h.regular ξ (by linarith)
  have hy := h.regular η (by linarith)
  simp only [withLayer,hx.mean,hy.mean]
  rw [← avg_sub (hy.ring_cont ..) (hx.ring_cont ..)]
  exact avg_bound fun a => (h.inside a).lip hξ hη t

omit [Fintype I] in
theorem bend (hξ : |ξ| ≤ 1/4) (hρ : |ρ| ≤ 1) (t : I → ℝ) :
    let H := withLayer G l i S k
    |H (ξ+ρ) t + H (ξ-ρ) t - 2*H ξ t| ≤ 128*c*ρ^2 := by
  have hx := h.regular ξ (by linarith)
  have hy := h.regular (ξ+ρ) (by linarith [abs_add_le ξ ρ])
  have hz := h.regular (ξ-ρ) (by linarith [abs_sub ξ ρ])
  have hh (x y z : ℝ) : x+y-2*z = (x-z)-(z-y) := by ring
  simp only [withLayer,hx.mean,hy.mean,hz.mean]
  rw [hh,← avg_sub (hy.ring_cont ..) (hx.ring_cont ..),
    ← avg_sub (hx.ring_cont ..) (hz.ring_cont ..),
    avg_double (hy.ring_cont ..) (hx.ring_cont ..) (hx.ring_cont ..) (hz.ring_cont ..)]
  refine avg_bound fun a => ?_
  rw [← hh]
  exact (h.inside a).bend hξ hρ t

theorem mixed (hξ : |ξ| ≤ 1/4) (hη : |η| ≤ 1/4) (t u : I → ℝ) :
    let H := withLayer G l i S k
    |(H η (t+u)-H η t)-(H ξ (t+u)-H ξ t)| ≤ 1040*c*(∑ i, |u i|)*|η-ξ| := by
  have hx := h.regular ξ (by linarith)
  have hy := h.regular η (by linarith)
  simp only [withLayer,hx.mean,hy.mean]
  rw [← avg_sub (hy.ring_cont ..) (hy.ring_cont ..),
    ← avg_sub (hx.ring_cont ..) (hx.ring_cont ..),
    avg_double (hy.ring_cont ..) (hy.ring_cont ..) (hx.ring_cont ..) (hx.ring_cont ..)]
  exact avg_bound fun a => (h.inside a).mixed hξ hη t u

end Round

end Knots

end Exciton
