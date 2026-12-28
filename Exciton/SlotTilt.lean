module

public import Exciton.SlotDriver
public import Exciton.PortConservation

/-! Exact removal of the uniform chemical field in the prescribed number sector, including all counterflow phases. -/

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

theorem preserves_charge (he : ∀ i, Even (side s r i * N i)) :
    Conserves boardCharge (spinBoard h hu hw hN ρ) := by
  obtain ⟨δ,hd⟩ := sign_choice h hu hw hN he
  have ht := (building h hu hw N).network_conserves
    (Tile.external (plan h hu hw d) N).directs (hd ρ)
  rw [← network_eq h hu hw hN ρ hd]
  intro σ τ hc
  rw [pull_apply] at hc
  rw [number_law h hu hw σ,number_law h hu hw τ,ht _ _ hc]

def assembledSpin (a : ℝ) (t : ℂ) : Mat (Board s r N) :=
  sumLocal (driver (N:=N) h hu hw a t) +
    (-a*U) • ∑ o : Point N, ∑ v : Reach d, outerOp h hu hw ρ o v

theorem tilted_matrix (a : ℝ) (t : ℂ) :
    (-a*U) • spinBoard h hu hw hN ρ + Desk.field boardCharge t =
    (((-a*U:ℝ):ℂ)*chargeShift h hu hw hN) • 1 + assembledSpin (N:=N) h hu hw ρ a t := by
  rw [spinBoard,assembledSpin,driver_total,smul_add,smul_add,← Complex.coe_smul (-a*U)
    (chargeShift h hu hw hN • (1 : Mat (Board s r N))),smul_smul]
  abel

theorem tilted_exact (he : ∀ i, Even (side s r i * N i)) (a : ℝ) (t : ℂ) (q : ℝ) :
    fixedTrace boardCharge q (exp ((-a*U) • spinBoard h hu hw hN ρ)) =
    Complex.exp (((-a*U:ℝ):ℂ)*chargeShift h hu hw hN-t*q) *
      fixedTrace boardCharge q (exp (assembledSpin (N:=N) h hu hw ρ a t)) := by
  have hh := fixed_shift ((preserves_charge h hu hw hN ρ he).smul (-a*U)) t q
  rw [tilted_matrix h hu hw hN ρ,fixed_scalar] at hh
  rw [Complex.exp_sub,div_mul_eq_mul_div,hh,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

end Atlas

end Exciton
