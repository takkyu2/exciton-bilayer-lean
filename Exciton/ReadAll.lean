module

public import Exciton.ReadBlock
public import Exciton.ReadArc

/-! Cancellation of the mean with the canonical selector and nonvanishing of the unperturbed central signal. -/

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

def scalarPart (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F : ℝ) (t : ℂ) :=
  transform (spineLaw hu hw d s r a) (bankLaw d s r a) (a*F) (t*Complex.I)

def centerCharge (s r : ℕ) [NeZero s] [NeZero r] (N : Axis d → ℕ) [∀ i, NeZero (N i)]
    (a F : ℝ) :=
  (Fintype.card (Point N):ℝ) * expected (spineLaw hu hw d s r a) (bankLaw d s r a) (a*F)

theorem product_charge (ha : 0 < a) (F : ℝ) (N : Axis d → ℕ) [∀ i, NeZero (N i)] :
    let H := drivenHeat (N:=N) h hu hw a F
    Complex.exp (-(centerCharge hu hw s r N a F*t₀*Complex.I)) * cutAll H t₀ =
      wholeTrace H * scalarPart hu hw d s r a F t₀ ^ Fintype.card (Point N) := by
  intro H
  rw [unroll_cut]
  simp only [H,cut_formula h hu hw t₀ ha F,prod_mul_distrib,prod_const,card_univ,
    wholeTrace,scalarPart,centerCharge,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [← Complex.exp_nat_mul,Complex.exp_neg]
  have he (q : ℝ) : (Fintype.card (Point N):ℂ) * (t₀*Complex.I*q) =
      (Fintype.card (Point N):ℂ)*q*t₀*Complex.I := by ring
  rw [he,← mul_assoc,mul_left_comm _ (∏ x, cellTrace _ x),inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_one]

theorem part_live (hc : Period (spineLaw hu hw d s r a) (bankLaw d s r a) (a*F) C₁ ε)
    (ht : withinArc d s r a F C₁ t₁) (hp : 0 < arcFloor C₁ ε) :
    scalarPart hu hw d s r a F t₁ ≠ 0 :=
  norm_pos_iff.mp (hp.trans_le (hc.anchor ht))

theorem cut_live (ha : 0 < a)
    (hc : Period (spineLaw hu hw d s r a) (bankLaw d s r a) (a*F) C₁ ε)
    (ht : withinArc d s r a F C₁ t₁) (hp : 0 < arcFloor C₁ ε)
    (N : Axis d → ℕ) [∀ i, NeZero (N i)] :
    cutAll (drivenHeat (N:=N) h hu hw a F) t₁ ≠ 0 := by
  have hh := product_charge h hu hw t₁ ha F N
  dsimp only at hh
  exact right_ne_zero_of_mul
    (hh.trans_ne (mul_ne_zero (alive_all h hu hw ha F N) (pow_ne_zero _ (part_live hu hw hc ht hp))))

end Atlas

end Exciton
