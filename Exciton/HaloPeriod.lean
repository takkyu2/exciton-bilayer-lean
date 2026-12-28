module

public import Exciton.Halo
public import Exciton.HaloCycle

/-! Periodicity and regularity of the correction to the full Fock trace. -/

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

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

variable {φ : Point N → ℂ}

open Knots
variable {i : Point N} {k₀ : ℕ}

variable {j : Point N} {x y x' y' : ℂ}

theorem curve_repeat (ht : parallel θ φ) (C : Point N → Option Letter) (ψ z : ℂ) :
    P.curve hN θ C ψ z = P.curve hN φ C ψ z := by
  have he : (P.atPoint θ C ψ z).exactRead P.m = (P.atPoint φ C ψ z).exactRead P.m := by
    let u := (P.atPoint θ C ψ z).fugacity
    change readSource h hu hw P.ρ P.β P.v P.κ₀ P.m θ C u ψ =
      readSource h hu hw P.ρ P.β P.v P.κ₀ P.m φ C u ψ
    simp only [read_tag,reading,meter_repeat (h:=h) (hu:=hu) (hw:=hw) ht]
  rw [curve,curve,Scene.ratio,Scene.ratio,he,P.ref_turn hN φ θ,P.ref_turn hN φ φ,
    adjustment,adjustment,P.cosine_repeat ht,P.label_repeat ht]

theorem reduced_cycle (C : Point N → Option Letter) (ψ z : ℂ) :
    Cycle (P.reduced hN C ψ z) := by
  intro x y he
  have ht : parallel (realLift x) (realLift y) := by
    intro i
    rcases he i with h₁|h₁ <;> simp [realLift,h₁]
  exact congrArg (fun v => Real.log ‖v‖) (P.curve_repeat hN ht C ψ z)

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN

theorem regular (hc : clear C) (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2) :
    Knots.Regular (P.reduced hN C ψ z₀) := by
  intro B t
  let f (z : ℂ) (i : Point N) := if i ∈ B then (t i:ℂ) else z
  have hd (i) : Differentiable ℂ (f · i) := by unfold f; split <;> fun_prop
  have he : ∀ c : ℝ, ∀ o, |(f c o).im| ≤ 1 := by
    intro c o; unfold f; split <;> simp
  have hh : Continuous fun c : ℝ => P.curve hN (f c) C ψ z₀ :=
    (q.analytic_line hN (S:={z : ℂ | z.im = 0}) hd (by
      intro z hz o
      change z.im = 0 at hz
      unfold f; split <;> simp [hz]) hc hp hz).continuousOn.comp_continuous
        Complex.continuous_ofReal (fun _ => rfl)
  have hx : Continuous fun c : ℝ => Real.log ‖P.curve hN (f c) C ψ z₀‖ :=
    hh.norm.log fun c => norm_ne_zero_iff.mpr (q.curve_ne hN (he c) hc hp hz)
  have hp' (c : ℝ) : realLift (pool B t c) = f c := by
    funext o
    by_cases ho : o ∈ B <;> simp [f,realLift,pool,ho]
  change Continuous fun c => Real.log ‖P.curve hN (realLift (pool B t c)) C ψ z₀‖
  simp_rw [hp']
  exact hx

end Settings
end Tide

end Atlas

end Exciton
