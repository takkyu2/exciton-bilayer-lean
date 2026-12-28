module

public import Exciton.ReadTable
public import Exciton.ReservoirArc
public import Exciton.KnotScale

/-! The ideal amplitude of each tree register is nonsingular on a prescribed central number arc. -/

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

def clear (B : Point N → Option Letter) :=
  ∀ o, B o = none ∨ ∃ b i, B o = some (.hop b i)

def arcFloor (C ε : ℝ) := Real.exp (-(C^2)/4) - ε

def withinArc (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F C t : ℝ) :=
  |t| * Reservoir.width (bankLaw d s r a) (a*F) ≤ C

omit [∀ (i : Axis d), NeZero (N i)] in
theorem hop_floor {z : ℂ} (hz : |z.im| ≤ 1) (v κ : ℝ)
    (hB : clear B) (o : Point N) : 1/3 ≤ ‖nameOf v κ z (B o)‖ := by
  rcases hB o with h | ⟨b,i,h⟩
  · rw [h,nameOf,norm_one]; norm_num
  rw [h,nameOf,markValue,norm_mul,Letter.signal,Complex.ofReal_one,norm_one,mul_one,
    Letter.charge,Coupled.norm_phase]
  have hp : -(1:ℝ) ≤ -((Coupled.shift i:ℝ)*z.im) := by
    have hh := abs_le.mp hz
    cases i <;> simp [Coupled.shift] <;> linarith
  apply le_trans _ (Real.exp_le_exp.mpr hp)
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])

omit [∀ (i : Axis d), NeZero (N i)] in
theorem spine_floor (ha : 0 < a)
    (hc : Period (spineLaw hu hw d s r a) (bankLaw d s r a) (a*F) C₁ ε)
    (ht : withinArc d s r a F C₁ t₁) (o : Point N) :
    ‖(exp (drivenHeat h hu hw a F (spineId s r o))).trace‖ * arcFloor C₁ ε ≤
      ‖bareRead (drivenHeat h hu hw a F) t₁ (spineId s r o)‖ := by
  rw [reading_eq,(spine_data h hu hw ha F o).fourier]
  exact mul_le_mul_of_nonneg_left (hc.core ht) (norm_nonneg _)

omit [∀ (i : Axis d), NeZero (N i)] in
theorem lead_floor (ha : 0 < a)
    (hc : Period (spineLaw hu hw d s r a) (bankLaw d s r a) (a*F) C₁ ε)
    (ht : withinArc d s r a F C₁ t₁) (hp : 0 < arcFloor C₁ ε)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B)
    (v : ℝ) (o : Point N) :
    ‖(exp (drivenHeat h hu hw a F (spineId s r o))).trace‖ * arcFloor C₁ ε / 3 ≤
      ‖lead (drivenHeat h hu hw a F) κ B t₁ θ v o‖ := by
  rw [lead,norm_mul]
  refine le_trans ?_ (mul_le_mul (hop_floor B (hz o) v κ hB o)
    (spine_floor h hu hw ha hc ht o) (by positivity) (norm_nonneg _))
  exact le_of_eq (by ring)

end Atlas

end Exciton
