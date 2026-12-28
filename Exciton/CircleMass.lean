module

public import Exciton.CircleLog

/-! The angular quadrature is a positive ensemble of the unshifted, two-number canonical partition function. -/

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

include hN in
theorem density_sum (m : ℕ) (β v κ : ℝ) (hL : 2 * Fan.count (Arm d) r < L) :
    ∑ f : Point N → Fin L, density h hu hw ρ m β v κ (gridAngle L f) =
      (L:ℝ)^Fintype.card (Point N) * microscopic h w N m v β U ρ := by
  simp only [density,grid_lift,← sum_div,← Complex.re_sum,mass_mesh h hu hw hN ρ m β v κ hL]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,
    div_eq_iff (Real.exp_pos _).ne']
  ring

variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w} {ρ : Axis d → ℝ}

theorem tested.scale (ht : tested h hu hw ρ (N:=N) m β v κ a F γ)
    (f : Point N → Fin L) :
    jointWeight h hu hw ρ m β v κ L f =
      (((density h hu hw ρ m β v κ (gridAngle L f)) *
      Real.exp (β*(building h hu hw N).offset) : ℝ) : ℂ) := by
  rw [density,div_mul_cancel₀ _ (Real.exp_pos _).ne']
  have he := ht.blank (gridAngle L f)
  rw [grid_lift] at he ⊢
  exact Complex.ext rfl (Complex.pos_iff.mp he).2.symm

theorem tested.mean (ht : tested h hu hw ρ (N:=N) m β v κ a F γ)
    (L : ℕ) (b : (Point N → ℂ) → ℂ) :
    (Netting.avg (jointWeight h hu hw ρ m β v κ L) (fun f => b (mesh L ∘ f))).re =
      angularMean L (density h hu hw ρ m β v κ) (fun ξ => (b (realLift ξ)).re) := by
  rw [Netting.avg,angularMean]
  simp only [ht.scale,← Complex.ofReal_sum,Complex.div_ofReal_re,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,grid_lift]
  simp only [mul_right_comm _ (Real.exp _) _,← sum_mul,mul_div_mul_right _ _ (Real.exp_pos _).ne']

theorem tested.cosine (ht : tested h hu hw ρ (N:=N) m β v κ a F γ)
    (L : ℕ) (o u : Point N) :
    (harmonicMean h hu hw ρ m β v κ L o u).re =
      bulkPhase L (density h hu hw ρ m β v κ) o u := by
  rw [harmonicMean,ht.mean,bulkPhase]
  refine congrArg (angularMean L _) (funext fun ξ => ?_)
  simp [harmonic,realLift,Complex.exp_re]

end Atlas

end Exciton
