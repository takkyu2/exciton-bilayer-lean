module

public import Exciton.CoastSets

/-! The local corrections split even when written as differences of two mixed representations. -/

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
open Defect Coupled Desk
open scoped Kronecker
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {e : Y ≃ D.Config} {H K : Mat D.Config} {A B : Mat (Fock Z)}
    {J L : Mat (Fock Z × Y)}
variable {s' r' : Finset T} {F' I' : Finset ι}

variable {i : ι}

omit [Fintype ι] in
theorem contact_ends (e : Y ≃ D.Config)
    (hs : ∀ a ∈ G.ends i, a ∈ s ↔ a ∈ s') (hf : i ∈ F ↔ i ∈ F') :
    D.contactChange e s G g α δ ϕ F i = D.contactChange e s' G g α δ ϕ F' i := by
  simp only [contactChange,hf,mixedBond,mixedPair,mixedUnit,
    hs (G.l i) (by simp [Links.ends]),hs (G.r i) (by simp [Links.ends])]

theorem contact_union (e : Y ≃ D.Config) (hd : Disjoint (incident G s) (incident G s'))
    (hs : footprint G F ⊆ s) (hs' : footprint G F' ⊆ s')
    (g : Net Z R) (α : R → ι) (δ ϕ : ι → ℝ) :
    ∑ i ∈ incident G (s ∪ s'), D.contactChange e (s ∪ s') G g α δ ϕ (F ∪ F') i =
      (∑ i ∈ incident G s, D.contactChange e s G g α δ ϕ F i) +
      ∑ i ∈ incident G s', D.contactChange e s' G g α δ ϕ F' i := by
  rw [incident_union,sum_union hd]
  congr 1
  · refine sum_congr rfl fun i hi => D.contact_ends e ?_ ?_
    · intro a ha
      have ht : a ∉ s' := fun h => disjoint_left.mp hd hi (in_incident.mpr ⟨a,h,ha⟩)
      simp [ht]
    have ht : i ∉ F' := fun h => disjoint_left.mp hd hi (enclosed_incident hs' h)
    simp [ht]
  refine sum_congr rfl fun i hi => D.contact_ends e ?_ ?_
  · intro a ha
    have ht : a ∉ s := fun h => disjoint_left.mp hd.symm hi (in_incident.mpr ⟨a,h,ha⟩)
    simp [ht]
  have ht : i ∉ F := fun h => disjoint_left.mp hd.symm hi (enclosed_incident hs h)
  simp [ht]

omit [Fintype Z] [DecidableEq Z] in
theorem spin_source_union (hd : Disjoint s s') (z : ℂ) :
    D.spinSource (s ∪ s') z = D.spinSource s z + D.spinSource s' z := by
  ext u v
  simp only [spinSource,Desk.field,Matrix.add_apply,diagonal_apply,sum_union hd,
    Complex.ofReal_add,mul_add]
  split <;> simp

theorem source_change_union (e : Y ≃ D.Config) (hd : Disjoint s s') (z w : ℂ) :
    D.sourceChange e (s ∪ s') z w = D.sourceChange e s z w + D.sourceChange e s' z w := by
  rw [sourceChange,sourceChange,sourceChange,subSource,sum_union hd,
    D.spin_source_union hd,map_add,map_add,map_add,subSource,subSource]
  abel

theorem amendments_union (e : Y ≃ D.Config) (hd : Disjoint s s')
    (hi : Disjoint (incident G s) (incident G s'))
    (hs : footprint G F ⊆ s) (hs' : footprint G F' ⊆ s')
    (g : Net Z R) (α : R → ι) (δ ϕ : ι → ℝ) (u : ℝ) (z w : ℂ) :
    D.amendments e (s ∪ s') G g α δ ϕ u (F ∪ F') z w =
      D.amendments e s G g α δ ϕ u F z w + D.amendments e s' G g α δ ϕ u F' z w := by
  rw [amendments,D.source_change_union e hd,D.contact_union e hi hs hs',smul_add,
    amendments,amendments]
  abel

end Embed.Layout

end Exciton
