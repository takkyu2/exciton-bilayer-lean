module

public import Exciton.TrayLevels

/-! Explicit physical geometry for the matched number and angular estimates. -/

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

def Ready (h : Wide s r) (d : Bool) (ht : 0 < w) (hu : 0 < U)
    (ω b₀ b₁ δ C ε : ℝ) :=
  ((plan h hu ht d).first:ℝ) < ω * Fintype.card (Cell d s r) ∧
  (motif d).SingleCost s r w U ∧ (motif d).Exchange s r ht hu ∧ (motif d).Ports s r ht hu ∧
  ∀ b ∈ Set.Icc b₀ b₁, ∀ η : ℝ, δ ≤ η → η ≤ 1 - 2*ω →
    ∃ F ∈ Set.Icc (Reservoir.cold b₁ 1 ((2*s:ℝ)^3) δ) (Reservoir.hot ω),
      (motif d).Matched (beginAt (d:=d) (s:=s) (r:=r)) endAt s r ht hu b F
        (Fintype.card (Cell d s r)) η C ε

theorem ready_cell (d : Bool) (ht : 0 < w) (hw : 0 < ω) (ho : ω ≤ 1/2)
    (hs : 8 ≤ s) (hs' : 1352 * Reservoir.hot ω ≤ s) (hb : 1 ≤ b₀) (b₁ : ℝ)
    (hδ : 0 < δ) (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∃ Δ : ℝ, 0 < Δ ∧
    ∀ U : ℝ, ∀ hu : 0 < U, U ≤ Δ →
      Ready (wide hs r) d ht hu ω b₀ b₁ δ C ε := by
  have ha : 32 ≤ ω*s := by
    unfold Reservoir.hot at hs'
    rw [← mul_div_assoc,div_le_iff₀ hw] at hs'
    linarith
  filter_upwards [balanced_cell (xy d) ht (dim_le d) hs hs' hb b₁ 1 ((2*s:ℝ)^3)
    hδ hc he] with r hr instR
  obtain ⟨Δ,hΔ,hz⟩ := hr
  refine ⟨Δ,hΔ,fun U hu he => ?_⟩
  obtain ⟨hp,hq,hl,hf⟩ := hz U hu he
  refine ⟨broad (wide hs r) hu ht hw ho ha d,hp,hq,hl,?_⟩
  intro b hb η hl hh
  exact hf b hb beginAt endAt (geometry (wide hs r) hw ho ha d) hl hh

end Atlas

end Exciton
