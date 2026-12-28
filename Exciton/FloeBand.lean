module

public import Exciton.FloeDebit

/-! A single source value suffices after integration, with a relative loss independent of the volume. -/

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

open Saddle
variable {I : Type} [Fintype I] {v : I → Wind N} {b : I → ℝ}
    {M ξ η τ : ℝ} {φ₀ φ₁ φ₂ : Wind N → ℝ} {Φ : ℝ → Wind N → ℝ}

structure Band (Φ : ℝ → Wind N → ℝ) (φ₀ : Wind N → ℝ) (M : ℝ) : Prop where
  size : 1 ≤ M
  least : Tame φ₀
  window : ∀ x ∈ Saddle.room, Tame (Φ x)
  even : ∀ x ∈ Saddle.room, ∀ q, Φ x (-q) = Φ x q
  localize : ∀ x ∈ Saddle.room, Rectangles (Φ x) (1/64)
  convex : ∀ q, Bowl (fun x => -Φ x q) M
  site : ∀ q, ∃ y : ℝ, |y| ≤ 1/4 ∧ Φ y q = φ₀ q ∧
    ∀ x ∈ Saddle.room, M/16*(x-y)^2 ≤ φ₀ q - Φ x q
  floor : ∀ x t : ℝ, x ∈ Saddle.room → x+t ∈ Saddle.room → x-t ∈ Saddle.room → ∀ q,
    (1/2-Saddle.slack)*M*t^2 ≤ -Φ (x+t) q + -Φ (x-t) q - 2*(-Φ x q)

namespace Band
variable (h : Band Φ φ₀ M)
include h

theorem debit (ht : 0 < τ) (hs : M*τ^2 = Saddle.stride)
    (hx : ξ ∈ room) (hp : ξ+τ ∈ room) (hn : ξ-τ ∈ room) (q : Wind N) :
    debit (shell (Φ ξ) q) (shell φ₀ q) (shell (Φ (ξ+τ)) q) (shell (Φ (ξ-τ)) q) := by
  obtain ⟨y,hy,he,hg⟩ := h.site q
  have hc := (h.convex q).cost (by linarith only [h.size]) ht hy (Saddle.small hp) (Saddle.small hn)
    (by simp only [he]; linarith only [hg ξ hx]) (h.floor ξ τ hx hp hn q)
  rw [hs,he,mul_assoc _ M,hs] at hc
  have hm := mul_le_mul_of_nonneg_right hc (shell_pos (Φ ξ) q).le
  have hw (f : Wind N → ℝ) : exp (-f q - -Φ ξ q) * shell (Φ ξ) q = shell f q := by
    rw [shell,shell,← exp_add]
    congr 1; ring
  rw [mul_assoc,sub_mul,one_mul,hw,mul_assoc,sub_mul,add_mul,hw,hw] at hm
  exact hm

theorem below (hx : ξ ∈ room) (q : Wind N) :
    shell φ₀ q ≤ 1 * shell (Φ ξ) q := by
  obtain ⟨y,_,_,hg⟩ := h.site q
  have hm : 0 < M := by linarith only [h.size]
  rw [one_mul,shell,shell,exp_le_exp]
  linarith only [hg ξ hx,show 0 ≤ M/16*(ξ-y)^2 by positivity]

theorem common (d : GaussianDomain A N Λ) [Nonempty I]
    (hg : Stable (fun x => log (central A Λ v b (shell (Φ x)) 0)) M) :
    ∃ ξ ∈ room, central A Λ v b (shell (Φ ξ)) 0 ≤ (1+leakage)*central A Λ v b (shell φ₀) 0 := by
  obtain ⟨x,t,ht,hs,hx,hp,hn,he⟩ := hg.choose h.size
  have hu := d.debit (v:=v) (b:=b) (h.window x hx) h.least (h.window _ hp)
    (h.window _ hn) (h.debit ht hs hx hp hn)
  exact ⟨x,hx,hu.profit (d.central_pos (h.window x hx) _) (d.central_pos (h.window _ hp) _)
    (d.central_pos (h.window _ hn) _) he⟩

end Band

end Exciton.Boreas.Vortex
