module

public import Exciton.TideProject

/-! Exchange calibration with uniform field bounds, including the microscopic projections. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}

def roomSize (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] :=
  128 * (1 + Real.pi * Real.sqrt (2 * (2*s:ℝ)^3 * Fintype.card (Cell d s r)))

theorem wide_enough (h : Wide s r) (hω : 0 < ω) (ho : ω ≤ 1/2)
    (hs' : 1352 * Reservoir.hot ω ≤ s) (hb : 1 ≤ a) (ha : a ≤ b₁) (F : ℝ) (d : Bool) :
    128*(1+Real.pi*spanR d s r a F) ≤ roomSize d s r := by
  have hs : 32 ≤ ω*s := by
    unfold Reservoir.hot at hs'
    rw [← mul_div_assoc,div_le_iff₀ hω] at hs'
    linarith
  have hc := (geometry h hω ho hs d).realize beginAt endAt hb ha 1
  unfold roomSize
  gcongr
  exact Real.le_sqrt_of_sq_le (hc.width_upper _)

def IntervalFit (d : Bool) (_h : Wide s r) {U w : ℝ} (hu : 0 < U) (hw : 0 < w)
    (ω b₀ b₁ δ ε η γ : ℝ) :=
  0 < γ ∧ γ ≤ 1/1000000 ∧ 0 < η ∧ 6*ε + 1152*η ≤ γ ∧
  ∀ a ∈ Set.Icc b₀ b₁, ∀ y ∈ Set.Icc δ (1-2*ω), ∃ F ∈ Set.Icc 0 (hot ω),
    centeredFor hu hw d s r a F y ∧ Fine d s r hu hw a F (widthCost s b₁ ω) ε η ∧
      128*(1+Real.pi*spanR d s r a F) ≤ roomSize d s r

theorem interval_fit (d : Bool) (hw : 0 < w) (hω : 0 < ω) (ho : ω ≤ 1/2)
    (hs : 8 ≤ s) (hs' : 1352 * Reservoir.hot ω ≤ s) (hb : 1 ≤ b₀) (hb' : b₀ ≤ b₁)
    (hδ : 0 < δ₀) (hγ : 0 < γ) (hg : γ ≤ 1/1000000) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∃ Δ : ℝ, 0 < Δ ∧
    ∀ U : ℝ, ∀ hu : 0 < U, U ≤ Δ →
      IntervalFit d (wide hs r) hu hw ω b₀ b₁ δ₀ ε η γ ∧
      Tile.ExchangeWindow (side (d:=d) s r) (motifHop (wide hs r) w) U ω ∧
      ∀ v, 0 < v → v < w → TwoValues (motifHop (d:=d) (wide hs r) w v) w v := by
  obtain ⟨e,η,he,hη,harc,hd,hsmall⟩ := tolerance s b₁ (widthCost s b₁ ω) (half_pos hγ)
    (by linarith)
  have h0 := zero_lt_one.trans_le hb
  have h1 := h0.trans_le hb'
  refine ⟨e,η,he,hη,?_⟩
  filter_upwards [ready_window d hw hω ho hs hs' hb b₁ hδ (by norm_num : (0:ℝ) ≤ 2) he,
    tilt_threshold d s h1 hδ] with r hr hr' instR
  obtain ⟨Δ,hΔ,H⟩ := hr
  refine ⟨Δ,hΔ,fun U hu hU => ?_⟩
  obtain ⟨hh,hl⟩ := H U hu hU
  refine ⟨⟨hγ,hg,hη,by linarith,?_⟩,hl⟩
  intro a ha y hy
  obtain ⟨F,hF,hc'⟩ := hh.2.2.2.2 a ha y hy.1 hy.2
  have hp : 0 < Reservoir.cold b₁ 1 ((2*s:ℝ)^3) δ₀ := by
    unfold Reservoir.cold
    exact div_pos hδ (mul_pos (by positivity) (by positivity))
  have hk : Coupled.Range s b₀ b₁ (Reservoir.cold b₁ 1 ((2*s:ℝ)^3) δ₀) (hot ω) a F :=
    ⟨h0,ha.1,ha.2,hp,hF.1,hF.2,hs'⟩
  have hw' := ((motif d).core_bounds hh.2.2.1).window hk
  have hb' := span_bound (wide hs r) d hω ho hs' (hb.trans ha.1) ha.2 (hp.trans_le hF.1) hF.2
  have hC : Fine d s r hu hw a F (widthCost s b₁ ω) e η :=
    ⟨⟨h0.trans_le ha.1,hc'.2.2.1,hc'.2.2.2,hr'.trans hw'.above,hc'.2.1,
      (hsmall a ha.2).1⟩,harc,hb',(hsmall a ha.2).2⟩
  exact ⟨F,⟨hp.le.trans hF.1,hF.2⟩,hc'.1,hC,
    wide_enough (wide hs r) hω ho hs' (hb.trans ha.1) ha.2 F d⟩

end Atlas

end Exciton
