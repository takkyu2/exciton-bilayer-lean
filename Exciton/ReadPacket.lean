module

public import Exciton.ReadBankDrift
public import Exciton.ReadControl

/-! The finite angular sample normalized by the mean charge and the unperturbed zero-angle heat. -/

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

def packetValue (a F : ℝ) (z : ℂ) :=
  centerPart hu hw s r N a F z *
    (angular h hu hw ρ B (readTime d s r a F z) θ a F / idealValue h hu hw ρ θ a F) /
    (labelValue hu hw B θ a F * wholeTrace (drivenHeat (N:=N) h hu hw a F))

def clockValue (a F : ℝ) (z : ℂ) (n : ℕ) :=
  polynomial (prior h hu hw B θ a F z) (excess h hu hw ρ B θ l₀ a F z n) /
    (∏ o, idealAt h hu hw B θ a F z o) * bankOnly d s r a F z ^ Fintype.card (Point N)

theorem cancel_bank {B D A X Y P : ℂ} (hb : B ≠ 0) (hd : D ≠ 0)
    (h' : A * (B * X) = D * Y) : A * (P * X) / D = P / B * Y := by
  rw [div_eq_iff hd]
  rw [mul_right_comm (P/B) Y D,mul_assoc (P/B),← h']
  field_simp

namespace Fine
variable {hu : 0 < U} {hw : 0 < w}
variable (hC : Fine d s r hu hw a F K ε η)
include hC

include hN in
theorem clock_limit (z : ℂ) (hl : Whole l₀) (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) :
    Tendsto (clockValue h hu hw ρ B θ l₀ a F z) atTop (𝓝 (packetValue h hu hw ρ B θ a F z)) := by
  have hp := hC.base
  have ht := cosine_limit h hu hw hN ρ B θ l₀ hp.time.le hp.field hp.error.err hp.rates
    hp.offset hl hz 0 (readTime d s r a F z)
  have hb : (∏ o, idealAt h hu hw B θ a F z o) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => hC.ideal_ne h B θ z hz hB i
  have hd := mul_ne_zero (label_ne hu hw B θ hz hB a F) (alive_all h hu hw hp.time F N)
  refine ((ht.const_mul (centerPart hu hw s r N a F z)).div_const
    (labelValue hu hw B θ a F * wholeTrace (drivenHeat (N:=N) h hu hw a F))).congr ?_
  intro n
  simp only [Complex.ofReal_zero,zero_mul,neg_zero,Complex.exp_zero,one_mul]
  exact cancel_bank hb hd (bank_drift h hu hw B θ hp.time F z)
    (P:=polynomial (prior h hu hw B θ a F z) (excess h hu hw ρ B θ l₀ a F z n))

end Fine

end Atlas

end Exciton
