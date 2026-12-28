module

public import Exciton.ReadPacket
public import Exciton.ReadMove

/-! The exact central sample divided by the independent transform is the limit of locally controlled polynomials. -/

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

def quotientAt (a F : ℝ) (z : ℂ) :=
  packetValue h hu hw ρ B θ a F z / siteSignal hu hw d s r a F z ^ Fintype.card (Point N)

namespace Fine
variable {hu : 0 < U} {hw : 0 < w}
variable (hC : Fine d s r hu hw a F K ε η)
include hC

theorem signal_ne (hz : ‖z‖ ≤ 2) :
    siteSignal hu hw d s r a F z ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/4).trans_le (hC.base.region.pair hC.arc hz).1)

theorem central_clock (hz : ‖z‖ ≤ 2) (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) (n : ℕ) :
    clockValue h hu hw ρ B θ l₀ a F z n =
      sumAt (activeSet h hu hw ρ B (readTime d s r a F z) θ l₀ a F n) univ *
        siteSignal hu hw d s r a F z ^ Fintype.card (Point N) := by
  have hh (o : Point N) := hC.prior_eq h B θ z o
  have hp : (∏ o, prior h hu hw B θ a F z o) =
      (∏ o, idealAt h hu hw B θ a F z o) * treeOnly hu hw d s r a F z ^ Fintype.card (Point N) := by
    simp only [hh,prod_mul_distrib,prod_const,card_univ]
  have hn : (∏ o, idealAt h hu hw B θ a F z o) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => hC.ideal_ne h B θ z hθ hB i
  rw [clockValue,scale_sum _ (hC.prior_ne h B θ hz hθ hB),hp,signal_product,mul_pow,
    mul_assoc,mul_div_cancel_left₀ _ hn]
  rw [mul_comm (_^_) (sumAt ..),mul_assoc]
  rfl

include hN in
theorem stable (hz : ‖z‖ ≤ 2) (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) (hl : Whole l₀) :
    Stable adjacent (activeSet h hu hw ρ B (readTime d s r a F z) θ l₀ a F) 6 η
      (quotientAt h hu hw ρ B θ a F z) := by
  refine ⟨hC.local_bound h hN ρ B θ l₀ hz hθ hB hl,?_⟩
  refine ((hC.clock_limit h hN ρ B θ l₀ z hl hθ hB).div_const
    (siteSignal hu hw d s r a F z ^ Fintype.card (Point N))).congr ?_
  intro n
  rw [hC.central_clock h ρ B θ l₀ hz hθ hB n,mul_div_cancel_right₀ _ (pow_ne_zero _ (hC.signal_ne hz))]

end Fine

end Atlas

end Exciton
