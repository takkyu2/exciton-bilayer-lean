module

public import Exciton.SheenDistance

/-! Holomorphic dependence on angular lines by finite expansion of the charge arc. -/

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

variable {b₁ b₂ b₃ : Bool}

variable {t₀ : Point N → ℝ}

variable {f : ℂ → Point N → ℂ}

theorem diff_tag_arc {Z : Type} [Fintype Z] [DecidableEq Z] {A : ℂ → Mat (Fock Z)}
    (hA : Differentiable ℂ A) (m : ℕ) (c ψ : ℂ) (W : ℝ) :
    Differentiable ℂ fun y =>
      Glide.arc (fun z => taggedTrace m (A y) (c+z/W) ψ) (Real.pi*W) 0 := by
  have he (y : ℂ) :
      Glide.arc (fun z => taggedTrace m (A y) (c+z/W) ψ) (Real.pi*W) 0 =
        ∑ i : Fock Z, A y i i *
          Glide.arc (fun z => monomial m (c+z/W) ψ i.1.card i.2.card) (Real.pi*W) 0 := by
    simp_rw [taggedTrace,← arc_scale]
    exact arc_sum (fun (i : Fock Z) (z : ℂ) =>
      A y i i * monomial m (c+z/W) ψ i.1.card i.2.card) (fun i => by unfold monomial; fun_prop) _ _
  simp_rw [he]
  exact Differentiable.fun_sum fun i _ =>
    ((Matrix.entryLinearMap ℂ ℂ i i).toContinuousLinearMap.differentiable.comp hA).mul_const _

theorem diff_full_arc (hf : ∀ o, Differentiable ℂ (f · o)) (C : Point N → Option Letter)
    (ψ : ℂ) :
    Differentiable ℂ fun y => Glide.arc (fun z =>
      (P.atPoint (f y) C ψ z).exactRead P.m) (Real.pi*P.W) 0 := by
  change Differentiable ℂ fun y => Glide.arc (fun z =>
    readSource h hu hw P.ρ P.β P.v P.κ₀ P.m (f y) C ((P.a*P.F:ℝ)+z/P.W) ψ) (Real.pi*P.W) 0
  simp only [read_tag,tagged_eq,reading]
  apply diff_tag_arc
  exact ((diff_meter P.κ₀ hf).mul_const _).const_mul _

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem diff_gauge_arc {S : Set ℂ} (hf : ∀ o, Differentiable ℂ (f · o))
    (hv : ∀ t ∈ S, coverBand (f t)) (hc : clear C) (hp : phaseRoom ψ) :
    DifferentiableOn ℂ (fun t => P.gaugeArc hN (f t) ψ C) S := by
  have he (t : ℂ) :
      P.gaugeArc hN (f t) ψ C =
      Glide.arc (fun z => (P.atPoint (f t) C ψ z).exactRead P.m) (Real.pi*P.W) 0 /
        (P.atPoint (f t) C ψ 0).reference hN P.m := by
    rw [← arc_price]; rfl
  simp_rw [he]
  refine (P.diff_full_arc hf C ψ).differentiableOn.div
    (P.diff_ref hN C ψ 0 hf).differentiableOn ?_
  intro t ht h₀
  apply q.curve_ne hN (hv t ht) hc hp (show ‖(0:ℂ)‖ ≤ 2 by norm_num)
  rw [curve,Scene.ratio,h₀,div_zero]

end Settings
end Tide

end Atlas

end Exciton
