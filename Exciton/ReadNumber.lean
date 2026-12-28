module

public import Exciton.ReadTolerance
public import Exciton.ReadProject

/-! Parameters uniform in imbalance, box and twist for the positive canonical angular model. -/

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


open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}
open Census
open Filter Topology
variable {a : ℝ}
open Knots
variable {A L : Finset (Point N)} {η : ℝ}
open Reservoir
variable {t₁ C₁ : ℝ}
variable {ω b₀ b₁ δ y : ℝ}
variable {z : ℂ} {K : ℝ}

variable {γ : ℝ}

def NumberTest (d : Bool) (h : Wide s r) {U w : ℝ} (hu : 0 < U) (hw : 0 < w)
    (ω b₀ b₁ δ ε η γ : ℝ) :=
  ∀ a ∈ Set.Icc b₀ b₁, ∀ y ∈ Set.Icc δ (1-2*ω), ∃ F,
    centeredFor hu hw d s r a F y ∧ Fine d s r hu hw a F (widthCost s b₁ ω) ε η ∧
    ∀ (N : Axis d → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) → (∀ i, Even (side s r i * N i)) →
      576*(2*(Fintype.card (Cell d s r):ℝ)+1) ≤ γ*Fintype.card (Point N) →
      ∀ p : ℕ, (p:ℝ) = (1+y)*Fintype.card (Sites s r N)/2 →
      ∀ (ρ : Axis d → ℝ) (θ : BlockId s r N → ℂ), (∀ i, (θ i).im = 0) →
        sectorTest h hu hw ρ θ a F p (12320*γ)

theorem number_test (d : Bool) (hw : 0 < w) (hω : 0 < ω) (ho : ω ≤ 1/2)
    (hs : 8 ≤ s) (hs' : 1352 * Reservoir.hot ω ≤ s) (hb : 1 ≤ b₀) (hb' : b₀ ≤ b₁)
    (hδ : 0 < δ) (hγ : 0 < γ) (hg : γ ≤ 1/1000000) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∃ Δ : ℝ, 0 < Δ ∧
    ∀ U : ℝ, ∀ hu : 0 < U, U ≤ Δ →
      NumberTest d (wide hs r) hu hw ω b₀ b₁ δ ε η γ ∧
      Tile.ExchangeWindow (side (d:=d) s r) (motifHop (wide hs r) w) U ω ∧
      ∀ v, 0 < v → v < w → TwoValues (motifHop (d:=d) (wide hs r) w v) w v := by
  obtain ⟨e,η,he,hη,harc,hd,hsmall⟩ := tolerance s b₁ (widthCost s b₁ ω) hγ hg
  have h0 := zero_lt_one.trans_le hb
  have h1 := h0.trans_le hb'
  refine ⟨e,η,he,hη,?_⟩
  filter_upwards [ready_window d hw hω ho hs hs' hb b₁ hδ (by norm_num : (0:ℝ) ≤ 2) he,
    tilt_threshold d s h1 hδ] with r hr hr' instR
  obtain ⟨Δ,hΔ,H⟩ := hr
  refine ⟨Δ,hΔ,fun U hu hU => ?_⟩
  obtain ⟨hh,hl⟩ := H U hu hU
  refine ⟨?_,hl⟩
  intro a ha y hy
  obtain ⟨F,hF,hc'⟩ := hh.2.2.2.2 a ha y hy.1 hy.2
  have hp : 0 < Reservoir.cold b₁ 1 ((2*s:ℝ)^3) δ := by
    unfold Reservoir.cold
    exact div_pos hδ (mul_pos (by positivity) (by positivity))
  have hk : Coupled.Range s b₀ b₁ (Reservoir.cold b₁ 1 ((2*s:ℝ)^3) δ) (hot ω) a F :=
    ⟨h0,ha.1,ha.2,hp,hF.1,hF.2,hs'⟩
  have hw' := ((motif d).core_bounds hh.2.2.1).window hk
  have hb' := span_bound (wide hs r) d hω ho hs' (hb.trans ha.1) ha.2 (hp.trans_le hF.1) hF.2
  have hC : Fine d s r hu hw a F (widthCost s b₁ ω) e η :=
    ⟨⟨h0.trans_le ha.1,hc'.2.2.1,hc'.2.2.2,hr'.trans hw'.above,hc'.2.1,
      (hsmall a ha.2).1⟩,harc,hb',(hsmall a ha.2).2⟩
  refine ⟨F,hc'.1,hC,?_⟩
  intro N instN hN hv hx p hm ρ θ hθ
  have ht : p ≤ Fintype.card (Sites s r N) := by
    have hy' : y ≤ 1 := by linarith [hy.2]
    have hg : (p:ℝ) ≤ Fintype.card (Sites s r N) := by
      rw [hm]
      nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Sites s r N))]
    exact_mod_cast hg
  exact hC.projected (wide hs r) hN ρ θ hv hθ hc'.1 hm ht hγ hd hg hx

end Atlas

end Exciton
