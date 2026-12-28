module

public import Exciton.CircleCost

/-! Undo the energy shift and take the real logarithm of strictly positive microscopic readings. -/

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
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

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

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}

open Defect
variable {L m₀ : ℕ} {θ₀ : Point N → ℂ}

variable {m : ℕ} {ξ χ : Point N → ℝ}

def density (m : ℕ) (β v κ : ℝ) (ξ : Point N → ℝ) :=
  (microSector h hu hw ρ β v κ m (realLift ξ) (noneAt N)).re /
    Real.exp (β*(building h hu hw N).offset)

def tested {N : Axis d → ℕ} [∀ i, NeZero (N i)] (m : ℕ) (β v κ a F γ : ℝ) :=
  ∀ θ : Point N → ℂ, (∀ i, (θ i).im = 0) →
    angularTest h hu hw ρ β v κ m θ a F γ ∧ localTest h hu hw ρ β v κ m θ a F γ

variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w} {ρ : Axis d → ℝ}

theorem tested.blank (ht : tested h hu hw ρ (N:=N) m β v κ a F γ) (ξ : Point N → ℝ) :
    0 < microSector h hu hw ρ β v κ m (realLift ξ) (noneAt N) :=
  (ht _ (fun _ => rfl)).1.1

theorem tested.positive (ht : tested h hu hw ρ (N:=N) m β v κ a F γ) (ξ : Point N → ℝ) :
    0 < density h hu hw ρ m β v κ ξ :=
  div_pos (Complex.pos_iff.mp (ht.blank ξ)).1 (Real.exp_pos _)

theorem tested.near (ht : tested h hu hw ρ (N:=N) m β v κ a F γ)
    (hg : 4*γ ≤ 1/1000000) :
    NearCosine (N:=N) (side s r) (faceTotal h hu hw a κ) ρ (65696*γ)
      (density h hu hw ρ m β v κ) := by
  refine ⟨ht.positive,?_⟩
  intro ξ χ i hi
  have hh := (ht (realLift ξ) (fun _ => rfl)).2 (realLift χ) (by simp [realLift]) i
    (fun o ho => congrArg Complex.ofReal (hi o ho)) (noneAt N) none_clear i i
    (fun _ _ _ => rfl)
  let R (ξ : Point N → ℝ) := microSector h hu hw ρ β v κ m (realLift ξ) (noneAt N)
  have hr (ξ) : R ξ = ((R ξ).re:ℂ) := Complex.ext rfl (Complex.pos_iff.mp (ht.blank ξ)).2.symm
  dsimp only [R] at hr
  rw [none_label,one_mul,cost_change,← Complex.ofReal_exp,hr χ,hr ξ,
    ← Complex.ofReal_div,← Complex.ofReal_div,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  have he := near_log (Complex.pos_iff.mp (ht.blank χ)).1
    (Complex.pos_iff.mp (ht.blank ξ)).1 (by linarith : 32848*γ ≤ 1/2) hh
  rw [density,density,Real.log_div (Complex.pos_iff.mp (ht.blank χ)).1.ne' (Real.exp_pos _).ne',
    Real.log_div (Complex.pos_iff.mp (ht.blank ξ)).1.ne' (Real.exp_pos _).ne']
  apply (le_of_eq ?_).trans (he.trans (le_of_eq (by ring)))
  congr 1
  ring

end Atlas

end Exciton
