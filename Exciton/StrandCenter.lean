module

public import Exciton.StrandScale

/-! Exact cancellation of the centered source against the site scalings at fixed particle number. -/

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

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}
namespace Scene
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (D : Scene h hu hw N)

open Census Fragments
variable {P P' : Finset (BayPair h hu hw N ⊕ Place s r N)}
open scoped Classical

open Reservoir Knots
variable {K ε η ε' : ℝ}

def reference (hN : ∀ i, 3 ≤ N i) (m : ℕ) :=
  Complex.exp (-((D.a*D.F:ℝ):ℂ)*magnetization s r N m) *
    Complex.exp (baseline h hu hw hN D.a : ℂ) *
    normalizer h hu hw D.ρ D.C D.θ D.a D.F

def centered (m : ℕ) := magnetization s r N m = centerCharge hu hw s r N D.a D.F

def idealTotal := idealValue h hu hw D.ρ D.θ D.a D.F

theorem free_limit (hN : ∀ i, 3 ≤ N i) :
    Tendsto D.freePart atTop (𝓝 D.idealTotal) :=
  ideal_converges h hu hw hN D.ρ D.width D.θ D.a D.center

theorem reference_ne (ha : 0 < D.a) (hz : D.region) (hb : clear D.C)
    (hN : ∀ i, 3 ≤ N i) (m : ℕ) : D.reference hN m ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (packet_normal h hu hw D.ρ D.C D.θ ha D.F hz hb)

theorem base_product (m : ℕ) (hm : D.centered m) :
    ∏ o, D.base o = labelValue hu hw D.C D.θ D.a D.F * wholeTrace D.driverAt *
      Complex.exp (D.shift * magnetization s r N m) := by
  simp only [base,prod_mul_distrib,prod_const,card_univ,← Complex.exp_nat_mul]
  change magnetization s r N m = (Fintype.card (Point N):ℝ) * D.meanCell at hm
  rw [hm,Complex.ofReal_mul,Complex.ofReal_natCast,mul_left_comm D.shift,mul_assoc]
  rfl

theorem center_exact (hN : ∀ i, 3 ≤ N i) (m : ℕ) (hm : D.centered m) :
    D.sourceWeight hN m * (D.idealTotal * ∏ o, D.base o) = D.reference hN m := by
  rw [D.base_product m hm,sourceWeight,reference,normalizer,idealTotal]
  change (Complex.exp (-(((D.a*D.F:ℝ):ℂ) + D.shift) * magnetization s r N m) * _) *
    (_ * (_ * Complex.exp (D.shift * magnetization s r N m))) = _
  rw [neg_add,mul_comm D.shift,add_mul,neg_mul D.shift,Complex.exp_add,Complex.exp_neg,
    mul_comm _ D.shift]
  unfold driverAt
  field_simp

end Scene

end Atlas

end Exciton
