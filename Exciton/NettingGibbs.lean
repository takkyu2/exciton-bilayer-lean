module

public import Exciton.NettingPair

/-! Finite positive quadrature of canonical Gibbs averages for arbitrary separated tree pairs. -/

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

def jointWeight (m : ℕ) (β v κ : ℝ) (L : ℕ) (u : Point N → Fin L) :=
  microSector h hu hw ρ β v κ m (mesh L ∘ u) (noneAt N)

def harmonicMean (m : ℕ) (β v κ : ℝ) (L : ℕ) (o u : Point N) :=
  Netting.avg (jointWeight h hu hw ρ m β v κ L) (fun f => harmonic o u (mesh L ∘ f))

variable {m : ℕ}

theorem netting (ht : ∀ θ : Point N → ℂ, (∀ i, (θ i).im = 0) →
    angularTest h hu hw ρ β v κ m θ a F γ)
    (hL : 2 * Fan.count (Arm d) r < L) (o u : Point N) (ho : o ≠ u) (b c : Bool) :
    (∀ f : Point N → Fin L, 0 < jointWeight h hu hw ρ m β v κ L f) ∧
    ‖canonicalMean h hu hw ρ m β v (wordInsertion h hu hw κ (twinLetter o u b c)) -
      harmonicMean h hu hw ρ m β v κ L o u‖ ≤ 8212*γ := by
  have hr (f : Point N → Fin L) (i : Point N) : ((mesh L ∘ f) i).im = 0 :=
    real_mesh _ _
  have hp (f : Point N → Fin L) : 0 < jointWeight h hu hw ρ m β v κ L f :=
    (ht _ (hr f)).1
  refine ⟨hp,?_⟩
  have : NeZero L := ⟨(Nat.zero_lt_of_lt hL).ne'⟩
  rw [ratio_mesh _ _ _ _ _ _ _ _ _ hL,harmonicMean]
  apply Netting.average hp (fun f => harmonic_norm o u (hr f))
  intro f
  have he := (ht _ (hr f)).2 _ (twin_clear o u b c) o u (twin_support o u b c)
  rw [twin_symbol hu hw s r ho] at he
  exact he

end Atlas

end Exciton
