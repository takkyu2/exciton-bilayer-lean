module

public import Exciton.FloeHub

/-! The logarithm of the integrated central mass satisfies the required scalar estimates. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

open Saddle
variable {ξ η τ : ℝ} {φ₀ : Wind N → ℝ} {Φ : ℝ → Wind N → ℝ} {C : ℝ → ℝ}

namespace Extended
variable (h : Extended Φ φ₀ ψ C)
include h

theorem stable (d : GaussianDomain A N Λ) (hΛ : 0 < Λ) (hs : Suite A Λ a F c e) :
    Stable (hub A Λ F e Φ) (sizeR N) := by
  refine ⟨fun x hx => ?_,fun x hx hu => ?_,fun x t hx hp hn => ?_⟩
  · rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
    have he : Tendsto (fun y => |C y-C x| + sizeR N * |y-x|) (𝓝[Saddle.room] x) (𝓝 0) := by
      have h₁ : Tendsto C (𝓝[Saddle.room] x) (𝓝 (C x)) := h.base x hx
      have h₂ : Tendsto (fun y => y) (𝓝[Saddle.room] x) (𝓝 x) := nhdsWithin_le_nhds
      simpa using ((h₁.sub_const (C x)).abs.add ((h₂.sub_const x).abs.const_mul (sizeR N)))
    refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ he
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.dist_eq]
    exact d.log_bound (h.window _ hy) (h.window _ hx) (h.variation y hy x hx) _
  · have h₀ := Saddle.mem.mpr (by norm_num : |(0:ℝ)| ≤ 1/8)
    have he : centerAt A Λ F e (shell (Φ 0)) 0 ≤
        exp (-sizeR N/10000)*centerAt A Λ F e (shell (Φ x)) 0 :=
      d.central_le (h.window _ h₀).envelope (h.window _ hx).envelope (perturb_le (h.rise x hx hu)) 0
    refine log_lt_log (d.central_pos (h.window _ h₀) _) (he.trans_lt ?_)
    apply mul_lt_of_lt_one_left (d.central_pos (h.window _ hx) _)
    rw [exp_lt_one_iff]
    linarith only [h.size]
  have he := rough_bend hs.waves (fees F) d hΛ h.bound h.tame (allow_sourceLine A c x)
    (allow_sourceLine A c t)
  rw [whole_sourceLine,← map_add,← map_sub,norm_sourceLine] at he
  rw [h.identity d e hp,h.identity d e hn,h.identity d e hx]
  simp only [norm_sourceLine]
  have hu := h.ceiling x t hx hp hn
  have hv := mul_nonneg (show 0 ≤ sizeR N by linarith only [h.size]) (sq_nonneg t)
  unfold sizeR Saddle.slack at *
  linarith only [(abs_le.mp he).2,hu,hv]

end Extended

end Exciton.Boreas.Vortex
