module

public import Exciton.BundleComm

/-! Incidence is the only information needed for two distinct bundles to be separated by a parity. -/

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

namespace Routed
variable (h : Routed π G g α)
include h
omit [Fintype T] [Fintype ι] in
theorem opposite (hs : Signs (fun z => π z = a) S) (ha : a ∈ G.ends i) (θ : R → ℝ) :
    Flips (doubled S) (bundle α g θ i) := by
  apply flip_bundle
  intro r hr
  rw [← hr,h r,mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact flip_link (hs.enter rfl (h.unique r).symm) (hs.leave (h.unique r).symm rfl) θ
  exact flip_link (hs.leave (h.unique r) rfl) (hs.enter rfl (h.unique r)) θ

omit [Fintype T] [Fintype ι] in
theorem aligned (hs : Signs (fun z => π z = a) S) (ha : a ∉ G.ends i) (θ : R → ℝ) :
    Commute (doubled S) (bundle α g θ i) := by
  have hu (r : R) (hr : α r = i) : π (g.dst r) = a ↔ π (g.src r) = a := by
    rw [← hr,h r,mem_insert,mem_singleton,not_or] at ha
    exact iff_of_false (Ne.symm ha.1) (Ne.symm ha.2)
  exact comm_bundle (fun r hr => hs.same (hu r hr)) (fun r hr => hs.same (hu r hr).symm) θ

omit [Fintype T] [Fintype ι] in
theorem far {x y : Z} (hx : π x ∉ G.ends i) (hy : π y ∉ G.ends i) (θ : R → ℝ) :
    Commute (bondOp x y) (bundle α g θ i) := by
  apply comm_bundle <;> intro r hr
  · obtain ⟨hd,hs⟩ := h.at_ends hr
    exact lift_lift (hop_hop (fun e => hx (e.symm ▸ hd)) (fun e => hx (e.symm ▸ hs))
      (fun e => hy (e.symm ▸ hd)) (fun e => hy (e.symm ▸ hs)))
  obtain ⟨hd,hs⟩ := h.at_ends hr
  exact lift_lift (hop_hop (fun e => hx (e.symm ▸ hs)) (fun e => hx (e.symm ▸ hd))
    (fun e => hy (e.symm ▸ hs)) (fun e => hy (e.symm ▸ hd)))

omit [Fintype T] in
theorem separate (hij : i ∉ G.near j) (θ : R → ℝ) :
    Commute (bundle α g θ i) (bundle α g θ j) := by
  have he := G.away.mp hij
  apply comm_bundle
  · intro r hr
    exact (h.far (he _ (h.at_ends hr).1) (he _ (h.at_ends hr).2) θ).symm
  intro r hr
  exact (h.far (he _ (h.at_ends hr).2) (he _ (h.at_ends hr).1) θ).symm

end Routed


end Embed

end Exciton
