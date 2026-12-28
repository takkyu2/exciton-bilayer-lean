module

public import Exciton.ReadImage
public import Exciton.DeskGrid
public import Exciton.ReadWindow

/-! Real tilt and exact coefficient extraction on the microscopic number lattice. -/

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

theorem ratio_plain {x y z : ℂ} (hz : z ≠ 0) :
    x/z / (y/z) = x/y := by
  simpa only [div_eq_mul_inv] using mul_div_mul_right x y (inv_ne_zero hz)

theorem ratio_real {x y : ℂ} (hx : x.im = 0) (hy : y.im = 0) :
    (x/y).im = 0 := by simp [Complex.div_im,hx,hy]

include hN in
theorem real_origin (he : ∀ i, Even (side s r i * N i))
    (hC : Calibrated d s r hu hw a F C₁ ε η) (hr : ∀ i, (θ i).im = 0) (x : ℝ) :
    (packetValue h hu hw ρ (noneAt N) θ a F x / packetValue h hu hw ρ (noneAt N) θ a F 0).im = 0 := by
  have hk := hC.field.1.scale.ne'
  have hs := block_conserves h hu hw hN ρ ((motif d).transverse s r hw hu a F) he a hk (a*F:ℝ)
  have ht := block_self h hu hw hN ρ ((motif d).transverse s r hw hu a F) he a F hk
  have hn := packet_normal h hu hw ρ (noneAt N) θ hC.time F (by simp [hr]) none_clear
  rw [packet_eq,packet_eq,ratio_plain hn,scan,blank_spin]
  apply ratio_real (reading_real hs ht (meter_real θ _ hr) _ _ _)
  simpa only [Complex.ofReal_zero] using reading_real hs ht (meter_real θ _ hr)
    (centerCharge hu hw s r N a F) (spanR d s r a F) 0

open Glide
variable {p : ℕ}

theorem assigned (hc : 1 ≤ spanR d s r a F) (hy : centeredFor hu hw d s r a F y)
    (hm : (p:ℝ) = (1+y)*Fintype.card (Sites s r N)/2) (hp : p ≤ Fintype.card (Sites s r N))
    (x : ℝ) :
    atoms (packetValue h hu hw ρ B θ a F) (Fintype.card (Sites s r N)) (spanR d s r a F) x =
      ((2*Fintype.card (Sites s r N)+1:ℕ):ℂ) *
        sector h hu hw ρ B θ a F p / normalizer h hu hw ρ B θ a F := by
  have hh := grid_number (h:=h) (hu:=hu) (hw:=hw)
    (show Fintype.card (Sites s r N) < 2*Fintype.card (Sites s r N)+1 by omega) hp
  rw [funext (packet_eq h hu hw ρ B θ a F),target_charge hu hw hy hm,atoms,← sum_div,
    ← atoms,extract_charge hc hh]
  rfl

end Atlas

end Exciton
