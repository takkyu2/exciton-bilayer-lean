module

public import Exciton.ShoreSets

/-! Measurements at disjoint physical cells and their spin boundaries are multiplicative. -/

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

theorem exchange_order {A : Type} [Semigroup A] {Y Z : A} (h : Commute Y Z) (X W : A) :
    X * Y * (Z * W) = X * Z * (Y * W) := by
  rw [mul_assoc,← mul_assoc Y,h.eq,mul_assoc,mul_assoc]

theorem inner_union (hd : Disjoint Q Q') (κ : ℝ) (C : Point N → Option Letter) (t ψ : ℂ)
    (θ : BlockId s r N → ℂ) :
    innerRead h hu hw κ C t ψ θ (Q ∪ Q') =
      innerRead h hu hw κ C t ψ θ Q * innerRead h hu hw κ C t ψ θ Q' := by
  let D := building h hu hw N
  let u := firstBias t ψ
  let v := secondBias t ψ
  let a₁ := reports_lens h hu hw κ (θ ∘ spineId s r)
  let a₂ := reports_letters h hu hw κ C
  have hs := full_apart (s:=s) (r:=r) hd
  have he : D.subSource (fullCells s r (Q ∪ Q')) u v =
      D.subSource (fullCells s r Q) u v + D.subSource (fullCells s r Q') u v := by
    rw [full_union,subSource,sum_union hs]; rfl
  have h₁ := D.source_based (fullCells s r Q) u v
  have h₂ := D.source_based (fullCells s r Q') u v
  unfold innerRead
  rw [he,Matrix.exp_add_of_commute _ _ (h₁.commute h₂ hs),a₁.collect_union hd,
    a₂.collect_union hd,exchange_order (h₂.heat.commute (a₁.collect_based Q) hs.symm),
    exchange_order ((h₂.heat.times (a₁.collect_based Q')).commute (a₂.collect_based Q) hs.symm)]

theorem edge_union (hd : Disjoint (touches h hu hw Q) (touches h hu hw Q'))
    (κ : ℝ) (C : Point N → Option Letter) (t ψ : ℂ) (θ : BlockId s r N → ℂ) :
    edgeRead h hu hw κ C t ψ θ (Q ∪ Q') =
      edgeRead h hu hw κ C t ψ θ Q * edgeRead h hu hw κ C t ψ θ Q' := by
  have hh := register_apart (s:=s) (r:=r) (hd.mono
    (show touches h hu hw Q \ Q ⊆ touches h hu hw Q from sdiff_subset)
    (show touches h hu hw Q' \ Q' ⊆ touches h hu hw Q' from sdiff_subset))
  rw [edgeRead,inner_union h hu hw (touched_apart h hu hw hd),border_split h hu hw hd,
    register_union,slice_union hh,edgeRead,edgeRead,← mul_kronecker_mul]

end Atlas

end Exciton
