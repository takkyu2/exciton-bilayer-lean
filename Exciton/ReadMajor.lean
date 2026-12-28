module

public import Exciton.ReadDegree
public import Exciton.CensusBound
public import Exciton.PulseCosine

/-! The local angular estimate supplies a uniform majorant for every selected clock. -/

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

def penalty (ε : ℝ) (o : Point N) :=
  ‖(exp (D (spineId s r o))).trace‖ * (6144^effort (B o) * delayConstant ε)

def durationFee (L : ℝ) (n : ℕ) := dt n * L * 6144^2

def volumeFee (L : ℝ) := 72 * L * 6144^2

theorem total_fee (o : Point N) {L : ℝ} (hL : 0 ≤ L) (hn : 0 < n') :
    (∑ _ ∈ ear n' o, durationFee L n') ≤ volumeFee L := by
  rw [sum_const,nsmul_eq_mul]
  have hp : 0 ≤ durationFee L n' := by unfold durationFee dt; positivity
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (ear_size o n')) hp).trans_eq
  push_cast
  unfold durationFee volumeFee dt
  field_simp

include hN in
theorem read_major (t : ℂ) {c₀ : Event N → ℂ} {L : ℝ}
    (hc : ∀ e, ‖c₀ e‖ ≤ L) (hn : 0 < n') (hl : Whole l₀)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1)
    (he : 0 ≤ ε) (hw' : Zone (Fan.count (Arm d) r) v₂ g κ) (hv : 1 ≤ v₂)
    (ha : ∀ o, AccurateAt (D (spineId s r o)) v₂ κ ε) :
    Major (factorAt c₀ n') (fun o p => display κ θ v₂ o p.2)
      (fun S => mismatch D κ B t θ l₀ S v₂) (fun o => penalty D B ε o * ‖numberTag loadAt t (spineId s r o)‖)
      (fun o p => (6144:ℝ)^effort (hear o p.2)) (fun _ => durationFee L n') := by
  constructor
  · exact fun o p => name_estimate hw' (hz o) _
  · intro S o
    apply (mismatch_bound hN D κ B θ l₀ S o t hn hl (hz o) he hw' hv (ha o)).trans_eq
    rw [prod_pow_eq_pow_sum,pow_add,penalty]
    ring
  · intro p
    have hh := ends_only hN (fun _ x => (6144:ℝ)^effort x) (by simp [effort]) p.2
    rw [hh,effort,pow_one,effort,pow_one,factorAt,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ dt n' by unfold dt; positivity),durationFee,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc _) (by unfold dt; positivity))
      (by norm_num)

end Atlas

end Exciton
