module

public import Exciton.ReadExpense

/-! Center the tray characteristic functions without cancelling a possibly zero spin characteristic function. -/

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

def centerPart (s r : ℕ) [NeZero s] [NeZero r] (N : Axis d → ℕ) [∀ i, NeZero (N i)]
    (a F : ℝ) (z : ℂ) :=
  Complex.exp (-(centerCharge hu hw s r N a F * readShift d s r a F z))

def trayPart (a F : ℝ) (z : ℂ) (o : Point N) :=
  ∏ i, bareRead (drivenHeat h hu hw a F) (readTime d s r a F z) (bankId o i)

omit [∀ (i : Axis d), NeZero (N i)] in
theorem tray_formula (ha : 0 < a) (F : ℝ) (z : ℂ) (o : Point N) :
    let H := drivenHeat h hu hw a F
    let S := spineLaw hu hw d s r a
    let Q := bankLaw d s r a
    baseAmp h hu hw a F z o * trayPart h hu hw a F z o =
      cellTrace H o * Complex.exp (readShift d s r a F z * expected S Q (a*F)) *
      bankOnly d s r a F z := by
  intro H S Q
  have hh (i : Rack d s r) :
      bareRead H (readTime d s r a F z) (bankId o i) =
      (exp (H (bankId o i))).trace * Complex.exp (readShift d s r a F z * (Q i).mean (a*F)) *
      (Q i).centeredExp (a*F) (readShift d s r a F z) := by
    rw [reading_eq,to_source]
    exact (bank_data h hu hw ha.le F o i).factor _
  rw [trayPart]
  simp only [hh,prod_mul_distrib,← Complex.exp_sum,← mul_sum,← Complex.ofReal_sum,cellTrace,
    expected,bulkMean,Complex.ofReal_add,mul_add,Complex.exp_add,S,H,baseAmp,baselineMean]
  change _ = _ * ∏ i, (Q i).centeredExp (a*F) (readShift d s r a F z)
  ring

theorem bank_drift (ha : 0 < a) (F : ℝ) (z : ℂ) :
    let H := drivenHeat (N:=N) h hu hw a F
    centerPart hu hw s r N a F z *
      ((∏ o, idealAt h hu hw B θ a F z o) * fromBank H (readTime d s r a F z)) =
      labelValue hu hw B θ a F * wholeTrace H * bankOnly d s r a F z ^ Fintype.card (Point N) := by
  intro H
  have he : fromBank H (readTime d s r a F z) =
      ∏ o : Point N, trayPart h hu hw a F z o := Fintype.prod_prod_type _
  simp only [idealAt,prod_mul_distrib,he,labelValue]
  rw [mul_assoc,← prod_mul_distrib]
  simp only [tray_formula h hu hw ha,prod_mul_distrib,prod_const,card_univ,
    wholeTrace,H,centerPart,centerCharge,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [← Complex.exp_nat_mul,Complex.exp_neg]
  have hx (q : ℝ) (s' : ℂ) : (Fintype.card (Point N):ℂ) * (s'*q) =
      (Fintype.card (Point N):ℂ)*q*s' := by ring
  rw [hx]
  field_simp

end Atlas

end Exciton
