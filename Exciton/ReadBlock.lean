module

public import Exciton.ReadTable

/-! The exact Fourier transform of one uncoupled cell and its bulk product. -/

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

def cellTrace (o : Point N) :=
  (exp (D (spineId s r o))).trace * ∏ i, (exp (D (bankId o i))).trace

def cutCell (o : Point N) :=
  bareRead D t₀ (spineId s r o) * ∏ i, bareRead D t₀ (bankId o i)

def wholeTrace := ∏ o, cellTrace D o

def cutAll :=
  (∏ o, bareRead D t₀ (spineId s r o)) * fromBank D t₀

theorem unroll_cut : cutAll D t₀ = ∏ o, cutCell D t₀ o := by
  simp only [cutAll,cutCell,fromBank,Fintype.prod_prod_type,prod_mul_distrib]

omit [∀ (i : Axis d), NeZero (N i)] in
theorem alive_cell (ha : 0 < a) (F : ℝ) (o : Point N) :
    cellTrace (drivenHeat h hu hw a F) o ≠ 0 :=
  mul_ne_zero (spine_data h hu hw ha F o).active
    (prod_ne_zero_iff.mpr fun i _ => (bank_data h hu hw ha.le F o i).active)

theorem alive_all (ha : 0 < a) (F : ℝ) (N : Axis d → ℕ) [∀ i, NeZero (N i)] :
    wholeTrace (drivenHeat (N:=N) h hu hw a F) ≠ 0 :=
  prod_ne_zero_iff.mpr fun o _ => alive_cell h hu hw ha F o

omit [∀ (i : Axis d), NeZero (N i)] in
theorem cut_formula (ha : 0 < a) (F : ℝ) (o : Point N) :
    let H := drivenHeat h hu hw a F
    let S := spineLaw hu hw d s r a
    let Q := bankLaw d s r a
    cutCell H t₀ o = cellTrace H o *
      Complex.exp (t₀*Complex.I * expected S Q (a*F)) * transform S Q (a*F) (t₀*Complex.I) := by
  intro H S Q
  have hh (i : Rack d s r) : bareRead H t₀ (bankId o i) =
      (exp (H (bankId o i))).trace * Complex.exp (t₀*Complex.I * (Q i).mean (a*F)) *
      (Q i).centeredExp (a*F) (t₀*Complex.I) := by
    rw [reading_eq]
    exact (bank_data h hu hw ha.le F o i).factor _
  rw [cutCell,reading_eq,(spine_data h hu hw ha F o).factor]
  simp only [hh,prod_mul_distrib,← Complex.exp_sum,← mul_sum,← Complex.ofReal_sum,cellTrace,
    expected,bulkMean,Complex.ofReal_add,mul_add,Complex.exp_add,transform,S,H]
  ring

end Atlas

end Exciton
