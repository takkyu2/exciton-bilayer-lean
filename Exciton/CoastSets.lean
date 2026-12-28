module

public import Exciton.WeaveEstimate

/-! Separation of disjoint contact footprints and their alternating differences. -/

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
variable {s' r' : Finset T} {F' I' : Finset ι}

omit [Fintype ι] [Fintype T] in
theorem footprint_union (G : Links T ι) (F F' : Finset ι) :
    footprint G (F ∪ F') = footprint G F ∪ footprint G F' := by
  ext i
  simp only [footprint,mem_biUnion,mem_union]
  grind

omit [Fintype T] in
theorem incident_union (G : Links T ι) (s s' : Finset T) :
    incident G (s ∪ s') = incident G s ∪ incident G s' := by
  ext i
  simp only [in_incident,mem_union]
  grind

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem footprint_disjoint (hd : Disjoint s s') (hs : footprint G F ⊆ s)
    (hs' : footprint G F' ⊆ s') : Disjoint F F' := by
  refine disjoint_left.mpr fun i h k => ?_
  have ha : G.l i ∈ G.ends i := by simp [Links.ends]
  exact disjoint_left.mp hd (hs (mem_biUnion.mpr ⟨i,h,ha⟩))
    (hs' (mem_biUnion.mpr ⟨i,k,ha⟩))

omit [Fintype T] [DecidableEq ι] in
theorem enclosed_incident (hs : footprint G F ⊆ s) : F ⊆ incident G s := by
  intro i hi
  have he : G.l i ∈ G.ends i := by simp [Links.ends]
  exact in_incident.mpr ⟨G.l i,hs (mem_biUnion.mpr ⟨i,hi,he⟩),he⟩

omit [Fintype T] in
theorem joint_sdiff (hd : Disjoint s s') (hr : r ⊆ s) (hr' : r' ⊆ s') :
    (s ∪ s') \ (r ∪ r') = (s \ r) ∪ (s' \ r') := by
  ext a
  have ha : a ∈ r → a ∈ s := fun h => hr h
  have hb : a ∈ r' → a ∈ s' := fun h => hr' h
  have hc : a ∈ s → a ∉ s' := fun h => disjoint_left.mp hd h
  simp only [mem_union,mem_sdiff]
  tauto

omit [Fintype ι] in
theorem mixed_factors (hd : Disjoint F F') {f g k : Finset ι → ℂ}
    (h : ∀ I ⊆ F, ∀ J ⊆ F', f (I ∪ J) = g I * k J) :
    Expansion.mixed f (F ∪ F') = Expansion.mixed g F * Expansion.mixed k F' := by
  rw [mixed_union hd]
  unfold Expansion.mixed
  rw [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [h i (mem_powerset.mp hi) j (mem_powerset.mp hj)]
  ring

end Embed.Layout

end Exciton
