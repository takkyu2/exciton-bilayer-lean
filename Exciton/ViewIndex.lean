module

public import Exciton.ViewRead

/-! Index the actual microscopic sites by a finite set independent of the number of cells. -/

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
  {S R' : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}

open Defect
variable {L m₀ : ℕ} {θ₀ : Point N → ℂ}

variable {m : ℕ} {ξ χ : Point N → ℝ}

variable {R : ℕ} {tol : ℝ} {n : ℕ}

abbrev howMany (d : Bool) (s r : ℕ) := Fintype.card (Wood d s r)

def treeList (d : Bool) (s r : ℕ) : Fin (howMany d s r) ≃ Wood d s r := (Fintype.equivFin _).symm

def listColor (d : Bool) (s r : ℕ) (j : Fin (howMany d s r)) := tint (treeList d s r j)

def listSite (h : Wide s r) (o : Point N) (j : Fin (howMany d s r)) :=
  treePoint h o true (treeList d s r j)

theorem unit_color (d : Bool) (s r : ℕ) (i : Fin (howMany d s r)) :
    |listColor d s r i| = 1 := by
  rcases tint_sign (treeList d s r i) with h | h <;> simp [listColor,h]

omit [NeZero r] in
theorem list_injective (o : Point N) : Function.Injective (listSite h o) := by
  intro i j he
  have ht := (coordinates (side s r) N).symm.injective he
  exact (treeList d s r).injective ((at_injective h _)
    (pack_injective (congrArg Prod.fst ht)))

omit [NeZero r] in
theorem list_sum (m : ℕ) (β v : ℝ) (o u : Point N) :
    (∑ i, ∑ j, (G (grid (specimen h w v N)) m U β 0 (listSite h o i) (listSite h u j)).re) =
      observedSum h w U β v m o u true true := by
  unfold observedSum listSite
  exact Fintype.sum_equiv (treeList d s r) _ _ fun i =>
    Fintype.sum_equiv (treeList d s r) _ _ fun _ => rfl

omit [NeZero r] in
theorem list_signal (m : ℕ) (β v κ : ℝ) (o u : Point N) :
    blockSignal (specimen h w v N) m U β κ (listSite h) (listColor d s r) o u =
      contrast h w U β v κ m o u true true := by
  unfold blockSignal contrast listSite listColor
  exact congrArg (_ * ·) (Fintype.sum_equiv (treeList d s r) _ _ fun i =>
    Fintype.sum_equiv (treeList d s r) _ _ fun _ => rfl)

end Atlas

end Exciton
