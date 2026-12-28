module

public import Exciton.PetalCover
public import Exciton.ShoreFactor

/-! Compatibility of the two kinds of marks on disjoint enlarged sets. -/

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

open Census Fragments
variable {P P' : Finset (BayPair h hu hw N ⊕ Place s r N)}

open scoped Classical

def admissible (P : Finset (BayPair h hu hw N ⊕ Place s r N)) :=
  P.toRight ⊆ (footprint (station h hu hw N) P.toLeft)ᶜ

theorem admissible_join (hd : Disjoint (occupied h hu hw P) (occupied h hu hw P')) :
    admissible h hu hw (P ∪ P') ↔ admissible h hu hw P ∧ admissible h hu hw P' := by
  have hh := full_apart (s:=s) (r:=r) (touched_apart h hu hw hd)
  obtain ⟨ha,hb⟩ := marks_cover h hu hw P.toLeft P.toRight
  obtain ⟨ha',hb'⟩ := marks_cover h hu hw P'.toLeft P'.toRight
  have h₁ := disjoint_left.mp (hh.mono hb ha')
  have h₂ := disjoint_left.mp (hh.symm.mono hb' ha)
  simp only [admissible,left_join,right_join,footprint_union,subset_iff,mem_union,
    mem_compl]
  grind

end Atlas

end Exciton
