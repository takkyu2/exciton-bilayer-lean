module

public import Exciton.CalmShift

/-! A quantitative physical alignment estimate for every displacement, with the temperature fixed before the volume. -/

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

def strengthScale (s : ℕ) (a : ℝ) := a/(1024*s)

include hN in
theorem align_ensemble (hf : (motif d).Coefficients s r hw hu a F) (ha : 0 < a)
    (ht : tested h hu hw 0 (N:=N) m β v ((motif d).transverse s r hw hu a F) a F γ)
    (hm : m ≤ Fintype.card (Sites s r N)) (hg : 4*γ ≤ 1/1000000)
    (he : 0 < ε) (he' : 16424*γ ≤ ε)
    (T : ℕ) [NeZero T] (hT : 40000000 * (2 * Real.pi / T)^2 ≤ ε)
    (hc : 65696*γ + Real.log T ≤ ε * strengthScale s a) (o u : Point N) :
    let κ := (motif d).transverse s r hw hu a F
    1 - bulkPhase (angleMesh d r * T) (density h hu hw 0 m β v κ) o u ≤
      (distance o u:ℝ)^2 * (3*ε) := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos _
  have hk : 0 < strengthScale s a := by unfold strengthScale; positivity
  exact (ht.near hg).local_order he hk (fun i => (face_total_bounds h hu hw hf ha.le i).1)
    (face_sum h hu hw hf ha.le) (angleMesh d r) T hT hc
    (fun x i y => (translation_error h hu hw hN ht (mesh_large d r T) hm x i y).trans
      (add_le_add le_rfl he')) o u

include hN in
theorem align_microscopic (hf : (motif d).Coefficients s r hw hu a F) (ha : 0 < a)
    (ht : tested h hu hw 0 (N:=N) m β v ((motif d).transverse s r hw hu a F) a F γ)
    (hm : m ≤ Fintype.card (Sites s r N)) (hg : 4*γ ≤ 1/1000000)
    (he : 0 < ε) (he' : 16424*γ ≤ ε)
    (T : ℕ) [NeZero T] (hT : 40000000 * (2 * Real.pi / T)^2 ≤ ε)
    (hc : 65696*γ + Real.log T ≤ ε * strengthScale s a) {o u : Point N} (ho : o ≠ u)
    (b c : Bool) :
    let κ := (motif d).transverse s r hw hu a F
    |1 - contrast h w U β v κ m o u b c| ≤ (distance o u:ℝ)^2 * (3*ε) + 8212*γ := by
  have hh := align_ensemble h hu hw hN hf ha ht hm hg he he' T hT hc o u
  have hx := density_contrast h hu hw hN ht (mesh_large d r T) hm ho b c
  dsimp only at hh ⊢
  exact (abs_sub_le _ _ _).trans (add_le_add (by
    rw [abs_of_nonneg (bond_nonneg _ ht.positive _ _)]
    exact hh) hx)

end Atlas

end Exciton
