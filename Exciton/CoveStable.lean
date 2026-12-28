module

public import Exciton.CoveHub

/-! Select one common scalar shift after the remote labels have been integrated. -/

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
variable {ξ η : ℝ} {φ₀ : Wind N → ℝ} {Φ : ℝ → Wind N → ℝ} {C : ℝ → ℝ}
    {x₀ y₀ : Point N}

namespace Extended
variable (h : Extended Φ φ₀ ψ C)
include h

theorem farStable (d : GaussianDomain A N Λ) (hΛ : 0 < Λ) (hs : Suite A Λ a F c e) :
    Stable (farHub A Λ c e x₀ y₀ Φ) (sizeR N) := by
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
    have he : remoteCenter A Λ c e x₀ y₀ (shell (Φ 0)) 0 ≤
        exp (-sizeR N/10000)*remoteCenter A Λ c e x₀ y₀ (shell (Φ x)) 0 :=
      d.central_le (h.window _ h₀).envelope (h.window _ hx).envelope (perturb_le (h.rise x hx hu)) 0
    refine log_lt_log (d.central_pos (h.window _ h₀) _) (he.trans_lt ?_)
    apply mul_lt_of_lt_one_left (d.central_pos (h.window _ hx) _)
    rw [exp_lt_one_iff]
    linarith only [h.size]
  have hW : Waves A a (farMap c (genAt F) x₀ y₀ c) (farMap c (genAt F) x₀ y₀ (genAt F))
      (outV A Λ c e x₀ y₀) := hs.waves.sectionOf (fun i : Remote c (genAt F) x₀ y₀ => i.val)
      Subtype.val_injective
  have he := rough_bend hW (outFee c x₀ y₀) d hΛ h.bound h.tame (p:=sourceLine N x) (w:=sourceLine N t)
    (fun _ z _ => closed_sourceLine A z x) (fun _ z _ => closed_sourceLine A z t)
  rw [whole_sourceLine,← map_add,← map_sub,norm_sourceLine] at he
  rw [h.farIdentity d e hp,h.farIdentity d e hn,h.farIdentity d e hx]
  simp only [norm_sourceLine]
  have hu := h.ceiling x t hx hp hn
  have hv := mul_nonneg (show 0 ≤ sizeR N by linarith only [h.size]) (sq_nonneg t)
  unfold sizeR Saddle.slack at *
  linarith only [(abs_le.mp he).2,hu,hv]


theorem farCommon (d : GaussianDomain A N Λ) (hΛ : 0 < Λ) (hs : Suite A Λ a F c e)
    (x y : Point N) :
    ∃ ξ ∈ room, remoteCenter A Λ c e x y (shell (Φ ξ)) 0 ≤
      (1+leakage)*remoteCenter A Λ c e x y (shell φ₀) 0 :=
  h.toBand.common d (h.farStable (x₀:=x) (y₀:=y) d hΛ hs)

end Extended

end Exciton.Boreas.Vortex
