module

public import Exciton.FlintDual

/-! Pair two dual directions in the finite sign sum. -/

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

variable {Ω Ω' Ω'' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}

variable {b' : E → E} {u₀ : E → ℝ}

structure Reciprocal (Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop) (W M : E →ₗ[ℝ] E) : Prop where
  left : Ω W 0
  right : Ω M 0
  cancel : ∀ x, W (M x) = x
  dual : ∀ y z, dot (W y) (M z) = dot y z

variable [FiniteDimensional ℝ E]

theorem Layer.dual_cost (h₀ : Layer P Q L V H R α β) (j : Jet f g H D)
    (hr : Traced r b) (hh : Traced h b') (ho : Cover Q L W R β) (hm : ∀ y, W (M y) = y)
    (hq : ∀ i x, ‖Q i (b x)‖ ≤ ‖Q i (L z)‖)
    (hq' : ∀ i x, ‖Q i (b' x)‖ ≤ ‖Q i (L w)‖)
    (k : I → T → ℝ) (x : E) :
    |elect L f (fun y => r y*h y) (Bath.total V) (Bath.total k) x -
      elect L f r (Bath.total V) (Bath.total k) x * elect L f h (Bath.total V) (Bath.total k) x| ≤
        2*(α*β*‖W z‖)*(α*β*‖M w‖) := by
  obtain ⟨M',d₀,d₁,hm',hs,hb,h₁,h₂⟩ := ho.pair
  have he : M' = M := LinearMap.ext fun y => by rw [← hm' (M y),hm]
  subst M'
  have hα := h₀.pos
  have hβ := h₀.weight
  exact (j.influence h₀.nn (h₀.test.mixed h₀.dist) L k x).cov_bound hs hb
    (by positivity) (by positivity) (h₀.local_cost hr hq h₁ x) (h₀.local_cost hh hq' h₂ x)

end Exciton.Glaze
