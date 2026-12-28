module

public import Exciton.ChorusSeed
public import Exciton.ChorusNet

/-! Pass an angular lower bound at one pair per cell pair to every pair of physical points. -/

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

open Defect
variable {L m₀ : ℕ} {θ₀ : Point N → ℂ}

variable {m : ℕ} {B₀ H₀ β₀ : ℝ}

def lowerScale (d : Bool) (_h : Wide s r) (β₀ U w v κ B₀ : ℝ) :=
  let L := localFactor β₀ U w v (2 * Fintype.card (Axis d))
  (B₀ / contrastPrice d s r κ / L^2) ^ (16 ^ moves (side (d:=d) s r) : ℕ)

omit [NeZero s] [NeZero r] in
theorem scale_pos (d : Bool) (h : Wide s r) (hw : 0 < w) (hu : 0 < U) (hb : 0 < β₀)
    (v : ℝ) (hk : 0 < κ) (hB : 0 < B₀) : 0 < lowerScale d h β₀ U w v κ B₀ := by
  have hL := zero_lt_one.trans_le (localFactor_ge hb hu hw.le v (2 * Fintype.card (Axis d)))
  have hC := price_pos d s r hk
  unfold lowerScale
  dsimp only
  positivity

include hN in
theorem chorus_all (ht : ∀ θ : Point N → ℂ, (∀ i, (θ i).im = 0) →
    angularTest h hu hw 0 β v κ m θ a F γ)
    (hL : 2 * Fan.count (Arm d) r < L) (hm : m ≤ Fintype.card (Sites s r N))
    (hw' : TwoValues (specimen h w v N) w v) (hk : 0 < κ)
    (hb : 0 < β₀) (hc : β₀ ≤ β) (hB : 0 ≤ B₀) (hH : 0 ≤ H₀)
    (hs : ∀ o u : Point N, o ≠ u → ∃ b c,
      B₀ / (1 + (distance o u:ℝ))^H₀ ≤ (measuredMean h hu hw 0 m β v κ L o u b c).re)
    (x y : Sites s r N) :
    lowerScale d h β₀ U w v κ B₀ /
      (2 + (distance (cell (side s r) N x) (cell (side s r) N y):ℝ)) ^
        (H₀ * (16 ^ moves (side (d:=d) s r) : ℕ)) ≤
      (G (grid (specimen h w v N)) m U β 0 x y).re := by
  have hC := price_pos d s r hk
  refine propagate (xDir d) hN hm hw'.le hw.le hw'.1
    (fun e => (hw'.both e).elim (fun he => hw'.2.1.le.trans he.ge) (fun he => he.ge))
    hu hb hc (div_nonneg hB hC.le) hH ?_ x y
  intro o u ho
  obtain ⟨b,c,hbc⟩ := hs o u ho
  obtain ⟨i,j,hi,hj,hij⟩ := contrast_seed (h:=h) (hu:=hu) (w:=w) hN hm (hb.le.trans hc) hk v o u b c
  rw [(observed_contrast h hu hw hN ht hL hm ho b c).1] at hbc
  exact ⟨i,j,hi,hj,(div_right_comm ..).le.trans ((div_le_div_of_nonneg_right hbc hC.le).trans hij)⟩

end Atlas

end Exciton
