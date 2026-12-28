module

public import Exciton.ReadCentral

/-! The Fourier sample normalized by insertion symbols changes little under a single measurement change on the complex disk. -/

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

namespace Fine
variable {hu : 0 < U} {hw : 0 < w}
variable (hC : Fine d s r hu hw a F K ε η)
include hC

theorem restore (hz : ‖z‖ ≤ 2) :
    packetValue h hu hw ρ B θ a F z =
    quotientAt h hu hw ρ B θ a F z * siteSignal hu hw d s r a F z ^ Fintype.card (Point N) := by
  rw [quotientAt,div_mul_cancel₀ _ (pow_ne_zero _ (hC.signal_ne hz))]

include hN in
theorem stable_packet (hz : ‖z‖ ≤ 2) (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) : packetValue h hu hw ρ B θ a F z ≠ 0 := by
  rw [hC.restore h ρ B θ hz]
  exact mul_ne_zero (hC.stable h hN ρ B θ _ hz hθ hB (entire _)).live
    (pow_ne_zero _ (hC.signal_ne hz))

variable (B' : Point N → Option Letter)

include hN in
theorem switch (hz : ‖z‖ ≤ 2) (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) (hb : clear B') (i : Point N)
    (hs : ∀ o, o ≠ i → B o = B' o) :
    ‖packetValue h hu hw ρ B' θ a F z / packetValue h hu hw ρ B θ a F z - 1‖ ≤
      3*(η*2^6) := by
  rw [hC.restore h ρ B' θ hz,hC.restore h ρ B θ hz,
    mul_div_mul_right _ _ (pow_ne_zero _ (hC.signal_ne hz))]
  have he := hC.stable h hN ρ B θ _ hz hθ hB (entire _)
  have he' := hC.stable h hN ρ B' θ _ hz hθ hb (entire _)
  apply he.change_one he' i
  intro n S hi
  exact same_set h hu hw ρ B _ θ _ B' (fun o ho => hs o (by rintro rfl; exact hi ho)) a F n

end Fine

end Atlas

end Exciton
