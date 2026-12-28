module

public import Exciton.ShipPhysical
public import Exciton.SpinUnits

/-! Each physical and each effective matrix retains its support under grouping into larger cells. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}

variable {O : Type} [DecidableEq O] {e : T → O} {S₀ : Finset O}
  {u v : D.Config}

omit [Fintype T] [Fintype Z] [DecidableEq T] [DecidableEq Z] [DecidableEq O] in
theorem covers (h : e a ∈ S₀) : RangeIn (e ∘ D.label) S₀ (D.piece a).p :=
  fun x => by simp [D.label_p,h]

omit [Fintype T] [DecidableEq T] [DecidableEq O] in
theorem A_based (h : e a ∈ S₀) : Based (e ∘ D.label) S₀ (D.A a) := by
  let I := D.piece a
  have hr : Conserves counts (isolated id I.f U) := by
    rw [isolate_id I.positive.proper,Magnet.shifted]
    exact (atHalf_conserves I.positive.proper U).sub ((Conserves.one _).smul _)
  have he := Based.piece I.injective (D.covers h) (Or.inl hr)
  rw [ship_isolated] at he
  exact he

omit [Fintype T] [DecidableEq T] [DecidableEq O] in
theorem unit_based (h : e a ∈ S₀) (i j : D.Spin a) :
    Based (e ∘ D.label) S₀ (D.unit a i j) :=
  Based.piece (D.piece a).injective (D.covers h) (Or.inr (atom_matched _ _ _))

omit [Fintype T] [DecidableEq T] [DecidableEq O] in
theorem P_based (h : e a ∈ S₀) : Based (e ∘ D.label) S₀ (D.P a) := by
  rw [← D.unit_proj]
  exact Based.sum _ (fun _ _ => D.unit_based h _ _)

omit [Fintype T] [DecidableEq T] [DecidableEq O] in
theorem units_based (h : ∀ a ∈ s, e a ∈ S₀) (u v : D.Config) :
    Based (e ∘ D.label) S₀ (D.units s u v) :=
  noncommProd_induction s _ _ (Based (e ∘ D.label) S₀)
    (fun _ _ => Based.times) .one fun _ ha => D.unit_based (h _ ha) _ _

omit [Fintype T] [Fintype ι] in
theorem bundle_based (h : Routed D.label G g α) (ht : ∀ a ∈ G.ends i, e a ∈ S₀) (θ : R → ℝ) :
    Based (e ∘ D.label) S₀ (bundle α g θ i) := by
  refine Based.sum _ ?_
  intro a ha
  obtain ⟨hl,hr⟩ := h.at_ends (mem_filter.mp ha).2
  exact Based.edge (j:=e ∘ D.label) (x:=g.dst a) (y:=g.src a) (ht _ hl) (ht _ hr) _

end Layout

end Embed

end Exciton
