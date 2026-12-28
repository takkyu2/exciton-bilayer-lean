module

public import Exciton.StrandSwitch

/-! Changing angles leaves a microscopic fragment unchanged whenever the changed cells miss its support. -/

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
variable {φ : BlockId s r N → ℂ}

def turnTo (φ : BlockId s r N → ℂ) : Scene h hu hw N := {D with θ := φ}

def agrees (φ : BlockId s r N → ℂ) (Q : Finset (Point N)) :=
  ∀ o ∈ Q, D.θ (spineId s r o) = φ (spineId s r o)

theorem turn_collect (he : D.agrees φ Q) :
    (reports_lens h hu hw D.width (D.θ ∘ spineId s r)).collect Q =
      (reports_lens h hu hw D.width (φ ∘ spineId s r)).collect Q := by
  induction Q using Finset.induction_on with
  | empty => exact (Reports.collect_empty _).trans (Reports.collect_empty _).symm
  | @insert o Q ho ih =>
    refine ((reports_lens h hu hw D.width (D.θ ∘ spineId s r)).collect_insert ho).trans
      (Eq.trans ?_ ((reports_lens h hu hw D.width (φ ∘ spineId s r)).collect_insert ho).symm)
    refine congrArg₂ (· * ·) ?_ (ih (fun i hi => he i (mem_insert_of_mem hi)))
    exact congrArg (lens h hu hw o D.width) (he o (mem_insert_self _ _))

theorem turn_start (he : D.agrees φ Q) :
    Partitioned.slice (registers s r Q) D.start =
    Partitioned.slice (registers s r Q) (D.turnTo φ).start := by
  unfold Partitioned.slice
  refine congrArg tensor ?_
  funext j
  by_cases hj : j ∈ registers s r Q
  · rw [ite_eq_left hj,ite_eq_left hj]
    have hh := he _ (register_mem.mp hj)
    rcases j with o|i
    · simp only [registerHome,spineId] at hh
      simp only [start,turnTo,width,clock,initialRead,cutTag,hh]
    rfl
  rw [ite_eq_right hj,ite_eq_right hj]

theorem turn_edge (he : D.agrees φ (touches h hu hw Q)) :
    D.edge Q = (D.turnTo φ).edge Q := by
  have hh : D.interior Q = (D.turnTo φ).interior Q := by
    rw [interior,innerRead,D.turn_collect (φ:=φ) (fun i hi =>
      he i (in_touches h hu hw Q hi))]
    rfl
  exact congrArg₂ (fun A B => A ⊗ₖ B) hh (D.turn_start
    (Q:=touches h hu hw Q \ Q) (φ:=φ) (fun i hi => he i (mem_sdiff.mp hi).1))

theorem turn_contribution (he : D.agrees φ (occupied h hu hw P))
    (S : Finset (Beats (Event N) n₀)) :
    D.contribution P S = (D.turnTo φ).contribution P S := by
  simp only [contribution,portion,D.turn_edge he]
  rfl

theorem turn_combined (he : D.agrees φ B) (S : Finset (Beats (Event N) n₀)) :
    D.combined n₀ B S = (D.turnTo φ).combined n₀ B S := by
  refine sum_congr rfl fun P hp => ?_
  have hf := (occupied_cover h hu hw).fits.mp (mem_powerset.mp hp)
  rw [D.turn_contribution (φ:=φ) (fun o ho => he o (hf ho)) S]
  refine congrArg (_ * ·) (prod_congr rfl fun o ho => ?_)
  simp only [discrepancy,turnTo,width,center,clock,banks,driverAt,mismatch,measured,readings,
    cutTag,lead,display,he o (mem_sdiff.mp ho).1]

end Scene

end Atlas

end Exciton
