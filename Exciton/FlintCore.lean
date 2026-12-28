module

public import Exciton.FlintMixed

/-! Rotate the exact thermal core, its free tails and the joint source at each contact. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton.Flint
set_option backward.isDefEq.respectTransparency false

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion Layout Defect Desk
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y : Type}

variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {U β : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {a c : T} {i : ι}
    {θ : R → ℝ} {V : ι → Mat (Fock Z)} {s : Finset T} {F I : Finset ι}
variable (D : Layout T Z U) (u : T → ℝ)

variable {δ ϕ : ι → ℝ}
variable [Fintype Y] [DecidableEq Y] (e : Y ≃ D.Config)

omit [DecidableEq T] in
theorem subsource (s : Finset T) (z w : ℂ) :
    rotate (physical D u) (D.subSource s z w) = D.subSource s z w := by
  simp only [subSource,islandSource,map_sum,map_add,map_sub,map_smul,← D.resident_matrix,
    Defect.levels,diag,one]

theorem residues (β : ℝ) (s r : Finset T) : rotate (physical D u) (D.residueAt β s r) =
    D.residueAt β s r := by
  have hf (a : Finset T) : rotate (physical D u) (D.force a) = D.force a := by
    induction a using Finset.induction_on with
    | empty => rw [D.force_empty,one]
    | @insert a S ha ih => rw [D.force_insert ha,times,ih,fixed D u (D.proj_size a)]
  have hc : rotate (physical D u) (D.cloud β r) = D.cloud β r := by
    induction r using Finset.induction_on with
    | empty => rw [D.cloud_empty,one]
    | @insert a S ha ih =>
      rw [D.cloud_add ha,times,ih,remainderAt,map_sub,heating,coefficient,
        fixed D u (D.proj_size a),fixed D u (D.energy_size a)]
  rw [residueAt,times,hc,hf]

omit [Fintype ι] in
theorem core (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (h₀ : D.Phases G g α 0 δ 0) (hi : I ⊆ F)
    (hp : ∀ i ∈ F, ϕ i = u (G.l i) - u (G.r i))
    (hg : ∀ i ∈ F, ∀ r, α r = i → θ r = u (D.label (g.dst r)) - u (D.label (g.src r)))
    (β t : ℝ) :
    rotate (physical D u) (D.contactCore G (bundle α g θ) F I β t) =
      D.contactCore G (bundle α g 0) F I β t := by
  simp only [contactCore,Layout.gain,map_add,coefficient,map_sum]
  congr 2
  · rw [sum_congr (rfl : footprint G F = _) (fun a _ => fixed D u (D.energy_size a))]
    rw [sum_congr (rfl : I = I) (fun i h => linked D u (hg i (hi h)))]
  · refine sum_congr rfl fun i ha => ?_
    rw [D.site_form hr (hθ.color i) (hθ.phase i),D.site_form hr (h₀.color i) (h₀.phase i)]
    exact sum_rotation D u (physical D u) D.unit (transition D u) (hp i (mem_sdiff.mp ha).1)
      g α δ

theorem revision (hs : ∀ i ∈ incident G s, ϕ i = u (G.l i) - u (G.r i))
    (g : Net Z R) (α : R → ι) (δ : ι → ℝ) (t : ℝ) (F : Finset ι) (z w : ℂ) :
    rotate (joint D u e) (D.amendments e s G g α δ ϕ t F z w) =
      D.amendments e s G g α δ 0 t F z w := by
  simp only [amendments,sourceChange,map_add,map_sub,coefficient,map_sum,joint_in,joint_out,
    subsource,relabel,spinSource,Desk.field,diag]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  rw [contactChange,contactChange,map_sub,shifted_bond D u e ∅ (hs i hi)]
  split
  · rw [map_zero]
  rw [shifted_bond D u e _ (hs i hi)]

end Exciton.Flint
