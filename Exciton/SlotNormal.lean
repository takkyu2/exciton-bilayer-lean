module

public import Exciton.SlotEvents

/-! Exact charge-selected trace of a sum of independent generators and three letter interactions per face. -/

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

def interactions (a κ : ℝ) : Mat (Board s r N) :=
  ∑ e : Event N, multiplier h hu hw ρ a κ e.2.1 e.2.2 • tensor (shoot s r κ e)

def blockGas (a κ : ℝ) (t : ℂ) : Mat (Board s r N) :=
  sumLocal (driver (N:=N) h hu hw a t) + interactions h hu hw ρ a κ

def faceShift (N : Axis d → ℕ) [∀ i, NeZero (N i)] (a : ℝ) :=
  ∑ _o : Point N, ∑ v : Reach d, (-a*U) * facePrice h hu hw v

include hN in
theorem remove_price (a : ℝ) (hk : κ ≠ 0) (t : ℂ) :
    assembledSpin (N:=N) h hu hw ρ a t =
    (faceShift h hu hw N a:ℂ) • 1 + blockGas h hu hw ρ a κ t := by
  simp only [assembledSpin,Finset.smul_sum,outer_events h hu hw hN ρ a hk,
    sum_add_distrib,faceShift,Complex.ofReal_sum,Complex.ofReal_mul,sum_smul,
    blockGas,interactions,Fintype.sum_prod_type]
  abel

def baseline (a : ℝ) :=
  (-a*U) * (chargeShift h hu hw hN).re + faceShift h hu hw N a

theorem trace_exact (he : ∀ i, Even (side s r i * N i)) (a : ℝ) (hk : κ ≠ 0) (t : ℂ) (q : ℝ) :
    fixedTrace boardCharge q (exp ((-a*U) • spinBoard h hu hw hN ρ)) =
    Complex.exp ((baseline h hu hw hN a:ℂ)-t*q) *
      fixedTrace boardCharge q (exp (blockGas (N:=N) h hu hw ρ a κ t)) := by
  have hr : ((chargeShift h hu hw hN).re:ℂ) = chargeShift h hu hw hN :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (shift_real h hu hw hN)).symm
  rw [tilted_exact h hu hw hN ρ he a t q,remove_price h hu hw hN ρ a hk,
    fixed_scalar,← mul_assoc,← Complex.exp_add,baseline,Complex.ofReal_add,
    Complex.ofReal_mul (-a*U),hr,sub_add_eq_add_sub]

end Atlas

end Exciton
