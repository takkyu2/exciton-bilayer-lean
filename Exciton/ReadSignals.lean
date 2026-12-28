module

public import Exciton.ReadKnot
public import Exciton.ReadAll

/-! Factorization into the Fourier signal, insertion symbol, ideal cosine, and a complex correction. -/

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

def spinWords (a F : ℝ) :=
  let κ := (motif d).transverse s r hw hu a F
  tensor (observe s r κ B) * exp (blockGas (N:=N) h hu hw ρ a κ (a*F:ℝ))

def angular (a F : ℝ) :=
  matrixSample loadAt (reader ((motif d).transverse s r hw hu a F))
    0 t₀ θ (spinWords h hu hw ρ B a F)

def idealValue (a F : ℝ) :=
  Complex.exp (landscape h hu hw ρ ((motif d).transverse s r hw hu a F) θ a
    (tiltIndex hu hw d s r a F))

def labelValue (a F : ℝ) :=
  ∏ o, nameOf (tiltIndex hu hw d s r a F) ((motif d).transverse s r hw hu a F)
    (θ (spineId s r o)) (B o)

def standard (a F : ℝ) :=
  labelValue hu hw B θ a F * cutAll (drivenHeat (N:=N) h hu hw a F) t₀

def ratioAt (a F : ℝ) :=
  angular h hu hw ρ B t₀ θ a F / idealValue h hu hw ρ θ a F / standard h hu hw B t₀ θ a F

theorem label_ne (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B)
    (a F : ℝ) : labelValue hu hw B θ a F ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => norm_pos_iff.mp
    ((by norm_num : (0:ℝ) < 1/3).trans_le (hop_floor B (hz i) _ _ hB i)))

theorem standard_ne (hC : Calibrated d s r hu hw a F C₁ ε η)
    (ht : withinArc d s r a F C₁ t₁)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) :
    standard h hu hw B t₁ θ a F ≠ 0 :=
  mul_ne_zero (label_ne hu hw B θ hz hB a F)
    (cut_live h hu hw hC.time hC.region ht hC.error.safe N)

theorem rescale (hC : Calibrated d s r hu hw a F C₁ ε η)
    (ht : withinArc d s r a F C₁ t₁)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) (n : ℕ) :
    let κ := (motif d).transverse s r hw hu a F
    let v := tiltIndex hu hw d s r a F
    let H := drivenHeat (N:=N) h hu hw a F
    excessTerm h hu hw ρ H κ B t₁ θ l₀ a v n * fromBank H t₁ =
      standard h hu hw B t₁ θ a F * sumAt (activeSet h hu hw ρ B t₁ θ l₀ a F n) univ := by
  intro κ v H
  rw [excessTerm,scale_sum _ (active_lead h hu hw κ B θ hC.time hC.region ht hC.error.safe hz hB v)]
  simp only [lead,prod_mul_distrib,standard,labelValue,cutAll,activeSet,H,v,κ]
  ring

end Atlas

end Exciton
