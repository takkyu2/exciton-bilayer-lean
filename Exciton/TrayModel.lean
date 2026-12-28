module

public import Exciton.TrayMirror
public import Exciton.AllExchange

/-! Common microscopic bounds and the explicit one-cell estimates hold for the same parameters. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 512

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

open Reservoir
variable {l' : Lone d s r} {ω : ℝ}

open Filter Topology
variable {b₀ b₁ δ C ε : ℝ}

theorem physical_window (d : Bool) (h : Wide s r) (ht : 0 < w) (hu : 0 < U)
    (hw : 0 < ω) (ho : ω ≤ 1/2) (hs : 32 ≤ ω*s) :
    Tile.ExchangeWindow (side (d:=d) s r) (motifHop h w) U ω := by
  have he := (complete h hu ht d).exchange_window hu ht hw (broad h hu ht hw ho hs d)
  rwa [show Tile.weights (plan h hu ht d) w = motifHop h w by
    funext v; exact (motif_eq h hu ht d v).symm] at he

theorem ready_window (d : Bool) (ht : 0 < w) (hw : 0 < ω) (ho : ω ≤ 1/2)
    (hs : 8 ≤ s) (hs' : 1352 * Reservoir.hot ω ≤ s) (hb : 1 ≤ b₀) (b₁ : ℝ)
    (hδ : 0 < δ) (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∃ Δ : ℝ, 0 < Δ ∧
    ∀ U : ℝ, ∀ hu : 0 < U, U ≤ Δ →
      Ready (wide hs r) d ht hu ω b₀ b₁ δ C ε ∧
      Tile.ExchangeWindow (side (d:=d) s r) (motifHop (wide hs r) w) U ω ∧
      ∀ v, 0 < v → v < w → TwoValues (motifHop (d:=d) (wide hs r) w v) w v := by
  filter_upwards [ready_cell d ht hw ho hs hs' hb b₁ hδ hc he] with r hr instR
  obtain ⟨Δ,hΔ,hz⟩ := hr
  have ha : 32 ≤ ω*s := by
    unfold Reservoir.hot at hs'
    rw [← mul_div_assoc,div_le_iff₀ hw] at hs'
    linarith
  exact ⟨Δ,hΔ,fun U hu he => ⟨hz U hu he,physical_window d (wide hs r) ht hu hw ho ha,
    fun _ => two (wide hs r) d⟩⟩

end Atlas

end Exciton
