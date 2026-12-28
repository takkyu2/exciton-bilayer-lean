module

public import Exciton.CoastMag

/-! All species and exchange corrections are in the local algebra of the closed neighborhood. -/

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
variable {e : Word X ≃ D.Config} {f : T → O} {a c : T}

variable {D}
namespace Wired

theorem unit (h : D.Wired e f) (ha : f a ∈ Q) {s₀ : Finset T} (hs : s₀ ⊆ s)
    (i j : D.Spin a) : Tied D.label s X Q (D.mixedUnit e s₀ a i j) := by
  unfold mixedUnit
  split
  next hi => exact Tied.inside (D.unit_based (e:=id) (hs hi) i j)
  exact h.based ha s i j

omit [Fintype ι] in
theorem bond (h : D.Wired e f) {i : ι} (hq : ∀ a ∈ G.ends i, f a ∈ Q)
    {s₀ : Finset T} (hs : s₀ ⊆ s) (g : Net Z R) (α : R → ι) (δ ϕ : ι → ℝ) :
    Tied D.label s X Q (D.mixedBond e s₀ G g α δ ϕ i) :=
  .sum _ fun _ _ => .sum _ fun _ _ => .coeff _ ((h.unit (hq (G.l i)
    (by simp [Links.ends])) hs _ _).times (h.unit (hq (G.r i) (by simp [Links.ends])) hs _ _))

theorem amendments (h : D.Wired e f) (hq : ∀ a ∈ s, f a ∈ Q)
    (ht : ∀ a ∈ footprint G (incident G s), f a ∈ Q)
    (g : Net Z R) (α : R → ι) (δ ϕ : ι → ℝ) (u : ℝ) (F : Finset ι) (z w : ℂ) :
    Tied D.label s X Q (D.amendments e s G g α δ ϕ u F z w) := by
  unfold Layout.amendments
  refine (h.source_change hq z w).add (Tied.real (Tied.sum _ fun i hi => ?_) _)
  have he (a) (ha : a ∈ G.ends i) := ht a (mem_biUnion.mpr ⟨i,hi,ha⟩)
  rw [contactChange]
  refine Tied.sub ?_ (h.bond he (empty_subset _) _ _ _ _)
  split
  · exact .zero
  exact h.bond he (Subset.refl _) _ _ _ _

end Wired

end Embed.Layout

end Exciton
