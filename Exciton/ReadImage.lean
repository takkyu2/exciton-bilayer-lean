module

public import Exciton.ReadSpace
public import Exciton.ReadPacket

/-! A single entire function per angular outcome, evaluated without choosing a logarithm of the trace. -/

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

def normalizer (a F : ℝ) :=
  idealValue h hu hw ρ θ a F *
    (labelValue hu hw B θ a F * wholeTrace (drivenHeat (N:=N) h hu hw a F))

theorem packet_eq (a F : ℝ) (z : ℂ) :
    packetValue h hu hw ρ B θ a F z =
      reading boardCharge (centerCharge hu hw s r N a F) (spanR d s r a F)
        (scan h hu hw ρ B θ a F) z / normalizer h hu hw ρ B θ a F := by
  rw [packetValue,← mul_div_assoc,div_div]
  unfold angular centerPart readTime readShift
  rw [reading_sample]
  rfl

theorem packet_entire (a F : ℝ) :
    Differentiable ℂ (packetValue h hu hw ρ B θ a F) := by
  simp_rw [funext (packet_eq h hu hw ρ B θ a F)]
  exact (reading_smooth boardCharge _ _ (scan h hu hw ρ B θ a F)).div_const _

theorem packet_origin (a F : ℝ) :
    packetValue h hu hw ρ B θ a F 0 =
      angular h hu hw ρ B 0 θ a F / normalizer h hu hw ρ B θ a F := by
  simp [packetValue,normalizer,centerPart,readShift,readTime,div_div]

theorem packet_normal (ha : 0 < a) (F : ℝ) (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1)
    (hB : clear B) : normalizer h hu hw ρ B θ a F ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (label_ne hu hw B θ hθ hB a F)
    (alive_all h hu hw ha F N))

open Glide

variable {p : ℕ}

omit [NeZero s] [NeZero r] in
theorem fit_cells (hc : 576*(2*(Fintype.card (Cell d s r):ℝ)+1) ≤ δ*Fintype.card (Point N))
    (hd : 0 < δ) :
    fit (Fintype.card (Sites s r N)) (Fintype.card (Point N)) δ := by
  refine enough _ (Fintype.card (Cell d s r)) _ ?_ hd ?_ hc
  · rw [card_box,card_point,card_point,mul_comm]
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Point N))

end Atlas

end Exciton
