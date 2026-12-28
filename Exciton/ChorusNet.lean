module

public import Exciton.ChorusPairs

/-! Exact quadrature with a small multiplicative error at each angle and a physical two-cell observable. -/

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

def detected (m : ℕ) (β v κ : ℝ) (o u : Point N) (b c : Bool) (θ : Point N → ℂ) :=
  microSector h hu hw ρ β v κ m θ (twinLetter o u b c) /
    microSector h hu hw ρ β v κ m θ (noneAt N)

def measuredMean (m : ℕ) (β v κ : ℝ) (L : ℕ) (o u : Point N) (b c : Bool) :=
  Netting.avg (jointWeight h hu hw ρ m β v κ L)
    (fun f => detected h hu hw ρ m β v κ o u b c (mesh L ∘ f))

variable {m : ℕ}

theorem detected_close (ht : angularTest h hu hw ρ β v κ m θ a F γ)
    {o u : Point N} (ho : o ≠ u) (b c : Bool) :
    ‖detected h hu hw ρ m β v κ o u b c θ / harmonic o u θ - 1‖ ≤ 8212*γ := by
  have he := ht.2 _ (twin_clear o u b c) o u (twin_support o u b c)
  rw [twin_symbol hu hw s r ho] at he
  exact he

include hN in
theorem observed_contrast (ht : ∀ θ : Point N → ℂ, (∀ i, (θ i).im = 0) →
    angularTest h hu hw 0 β v κ m θ a F γ)
    (hL : 2 * Fan.count (Arm d) r < L) (hm : m ≤ Fintype.card (Sites s r N))
    {o u : Point N} (ho : o ≠ u) (b c : Bool) :
    (measuredMean h hu hw 0 m β v κ L o u b c).re = contrast h w U β v κ m o u b c ∧
    |(harmonicMean h hu hw 0 m β v κ L o u).re - contrast h w U β v κ m o u b c| ≤
      8212*γ := by
  rw [← twin_mean h hu hw hN hm β v κ ho]
  obtain ⟨hp,he⟩ := netting h hu hw 0 ht hL o u ho b c
  refine ⟨?_,?_⟩
  · rw [ratio_mesh h hu hw 0 _ _ _ _ _ hL,measuredMean,Netting.avg]
    apply congrArg Complex.re
    refine congrArg (· / _) (sum_congr rfl fun f _ => ?_)
    exact mul_div_cancel₀ _ (hp f).ne'
  rw [abs_sub_comm,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans he

end Atlas

end Exciton
