module

public import Exciton.MicaLevy

/-! A quadratic charge for the mixed column in each generation. -/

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

open Bath Function
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]
    {R : I → I → ℝ} {d₀ d₁ : I → ℝ} {ρ r₀ : (I → T) → ℝ} {q : (I → T) → E}
    {V : I → T → E} {k : I → T → ℝ}
    {P Q : I → E →ₗ[ℝ] E} {α β γ : ℝ}

variable [FiniteDimensional ℝ E]

theorem Layer.levy (h : Layer P Q L V H R α β) (j : Jet f g H D) (hr : Traced r b)
    (hq : ∀ i x, ‖Q i (b x)‖ ≤ ‖Q i (L z)‖) (ho : Cover Q L W R β) (k : I → T → ℝ)
    (x : E) :
    ‖W (Glaze.levy (freq (shiftedU L f (Bath.total V) (Bath.total k)) x)
      (fun σ => r (L x + Bath.total V σ)) (fun σ => slopes L g (Bath.total V) σ x))‖ ≤
      4*(α*β)^2*‖W z‖ := by
  obtain ⟨M,d₀,d₁,hm,hs,hb,h₁,h₂⟩ := ho.pair
  have hα := h.pos
  have hβ := h.weight
  rw [show 4*(α*β)^2*‖W z‖ = 2*(α*β*‖W z‖)*(2*α*β) by ring]
  exact levy_bound (j.influence h.nn (h.test.mixed h.dist) L k x) hs hb
    (by positivity) (by positivity) (h.local_cost hr hq h₁ x)
    (j.sensitive h.mirror (h.test.test h₂) x) ho.symm hm

omit [FiniteDimensional ℝ E] in
theorem mixed_penalty {w' : E} (ha : ‖W w'‖ ≤ u*‖W y‖)
    (hb : ‖W w‖ ≤ u*‖W z‖) :
    ‖W (-w'-w)‖^2 ≤ (2*u)^2 * (‖W (y-0)‖^2+‖W z‖^2) := by
  rw [map_sub,map_neg,sub_zero]
  have hh := (norm_sub_le (-(W w')) (W w))
  rw [norm_neg] at hh
  have hu : ‖-W w'-W w‖ ≤ u*(‖W y‖+‖W z‖) := by rw [mul_add]; linarith only [hh,ha,hb]
  apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
  have hv := mul_le_mul_of_nonneg_left
    (show (‖W y‖+‖W z‖)^2 ≤ 4*(‖W y‖^2+‖W z‖^2) by nlinarith [sq_nonneg (‖W y‖-‖W z‖)])
    (sq_nonneg u)
  linarith only [hv]

end Exciton.Glaze
