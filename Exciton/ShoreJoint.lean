module

public import Exciton.CoastTag
public import Exciton.ShoreCut
public import Exciton.ShoreRotate

/-! The initial measurement factors into an interior matrix and a product of untouched registers. -/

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
variable {θ₀ : BlockId s r N → ℂ} {t₀ ψ : ℂ}

def jointRead (κ : ℝ) (C : Point N → Option Letter) (t ψ : ℂ)
    (θ : BlockId s r N → ℂ) (Q : Finset (Point N)) :=
  innerRead h hu hw κ C t ψ θ Q ⊗ₖ
    Partitioned.slice (registers s r Qᶜ) (initialRead κ C t θ)

theorem cut_transfer (κ : ℝ) (C : Point N → Option Letter) (t ψ : ℂ)
    (θ : BlockId s r N → ℂ) (Q : Finset (Point N)) :
    (building h hu hw N).Transfer (basis h hu hw N) (fullCells s r Q)
      (exp (populationSource (Sites s r N) (firstBias t ψ) (secondBias t ψ)) *
        reading h hu hw κ (θ ∘ spineId s r) C)
      (jointRead h hu hw κ C t ψ θ Q) := by
  have hh := ((building h hu hw N).transfer_source (basis h hu hw N)
    (fullCells s r Q) (firstBias t ψ) (secondBias t ψ)).heat.times
      (reading_transfer h hu hw κ (θ ∘ spineId s r) C Q)
  have he := mixed_source_heat h hu hw Q (add_bias t ψ)
  dsimp only at he
  rw [he,probe,Reports.displayAt,Reports.displayAt,
    ← Matrix.mul_assoc,← mul_kronecker_mul,← mul_kronecker_mul,cut_slice] at hh
  exact hh

def edgeRead (κ : ℝ) (C : Point N → Option Letter) (t ψ : ℂ)
    (θ : BlockId s r N → ℂ) (Q : Finset (Point N)) :=
  innerRead h hu hw κ C t ψ θ Q ⊗ₖ
    Partitioned.slice (registers s r (touches h hu hw Q \ Q)) (initialRead κ C t θ)

theorem edge_split (κ : ℝ) (C : Point N → Option Letter) (t ψ : ℂ)
    (θ : BlockId s r N → ℂ) (Q : Finset (Point N)) :
    jointRead h hu hw κ C t ψ θ Q = edgeRead h hu hw κ C t ψ θ Q *
      outerCopy (Fock (Sites s r N))
        (Partitioned.slice (registers s r (touches h hu hw Q))ᶜ (initialRead κ C t θ)) := by
  let B := touches h hu hw Q
  have hh : Q ⊆ B := subset_union_left
  have he : Qᶜ = (B \ Q) ∪ Bᶜ := by
    ext o
    have hu' : o ∈ Q → o ∈ B := fun he => hh he
    simp only [mem_compl,mem_union,Finset.mem_sdiff]; tauto
  have hd : Disjoint (B \ Q) Bᶜ := Disjoint.mono_left sdiff_subset disjoint_compl_right
  rw [jointRead,edgeRead,he,register_union,slice_union (register_apart hd),register_compl]
  change _ = _ * ((1:Mat (Fock (Sites s r N))) ⊗ₖ _)
  rw [← mul_kronecker_mul,Matrix.mul_one]

theorem edge_based (κ : ℝ) (C : Point N → Option Letter) (t ψ : ℂ)
    (θ : BlockId s r N → ℂ) (Q : Finset (Point N)) :
    Tied (building h hu hw N).label (fullCells s r Q) Register
      (registers s r (touches h hu hw Q)) (edgeRead h hu hw κ C t ψ θ Q) := by
  refine Tied.region (inner_read_based h hu hw κ C t ψ θ Q) ?_
  intro i hi
  exact ite_eq_right (fun hp => hi (register_mono sdiff_subset hp))

end Atlas

end Exciton
