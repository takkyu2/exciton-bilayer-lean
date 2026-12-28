module

public import Exciton.CoastFactor

/-! The empty marked region has weight one for every unmarked exchange schedule. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
open Desk Filter Topology Partitioned Clockwork Coupled
open scoped Kronecker
variable {O E : Type} [Fintype O] [DecidableEq O] {X : O → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    [Fintype E] [DecidableEq E] {n : ℕ} {l : List E} {Q : Finset O}
    {J₁ L : Mat (Fock Z × Word X)} {P W : ∀ i, Mat (X i)}
    {A : E → ∀ i, Mat (X i)}
variable {s' r' : Finset T} {F' I' : Finset ι}
variable {J₂ L₂ : Mat (Fock Z × Word X)} {Q' : Finset O}

omit [∀ i, Nonempty (X i)] in
theorem amendments_empty (e : Word X ≃ D.Config) (G : Links T ι)
    (g : Net Z R) (α : R → ι) (δ ϕ : ι → ℝ) (u : ℝ) (z w : ℂ) :
    D.amendments e ∅ G g α δ ϕ u ∅ z w = 0 := by
  have he : incident G ∅ = ∅ := by ext; simp [in_incident]
  have hs : D.spinSource ∅ (z+w) = 0 := by
    ext i j
    simp [spinSource,Desk.field,diagonal_apply]
  simp [amendments,he,sourceChange,hs,subSource]

omit [Fintype ι] in
theorem run_empty (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (P : ∀ i, Mat (X i)) (A : E → ∀ i, Mat (X i)) (l : List E) (S : Finset (Beats E n)) :
    D.patchRun G V β t ∅ ∅ ∅ ∅ 1 0 P A l S = 1 := by
  have hs (W : ∀ i, Mat (X i)) : Partitioned.slice ∅ W = 1 := by
    simp [Partitioned.slice,tensor_one]
  have hi : innerCopy (Word X) (1:Mat (Fock Z)) = 1 := one_kronecker_one
  have ho : outerCopy (Fock Z) (1:Mat (Word X)) = 1 := one_kronecker_one
  simp [patchRun,volume,patchTrace,hs,hi,ho,residueAt,D.force_empty,footprint,
    contactCore,gain,onsite,Passage.chain]

end Embed.Layout

end Exciton
