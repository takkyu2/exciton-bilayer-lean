module

public import Exciton.PetalPlace
public import Exciton.ShoreSupport

/-! A joint mark amplitude on the sum of contacts and thermally excited islands. -/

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

def contribution (P : Finset (BayPair h hu hw N ⊕ Place s r N))
    (S : Finset (Beats (Event N) n₀)) :=
  if admissible h hu hw P then D.portion P.toLeft P.toRight S else 0

theorem marked (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ) (n : ℕ) :
    Marked (ear n) (occupied h hu hw) D.contribution := by
  constructor
  · intro S
    have he : (∅ : Finset (BayPair h hu hw N ⊕ Place s r N)).toLeft = ∅ := by ext; simp
    have hf : (∅ : Finset (BayPair h hu hw N ⊕ Place s r N)).toRight = ∅ := by ext; simp
    simp [contribution,admissible,he,hf]
  · intro P S T ht
    rw [contribution,contribution,D.portion_local hN P.toLeft P.toRight ht]
  intro P P' S hh
  rw [contribution,contribution,contribution,admissible_join h hu hw hh,
    left_join,right_join,D.portion_union hd hh]
  split_ifs <;> simp_all only [and_self,mul_zero,zero_mul] <;> tauto

end Scene

end Atlas

end Exciton
