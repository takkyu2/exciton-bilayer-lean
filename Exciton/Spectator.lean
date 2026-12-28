module

public import Exciton.CountContacts

/-! An arbitrary weak contact leaves the energy of every other strong component unchanged. -/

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

omit [Fintype T] [Fintype ι] in
theorem spectator (h : Routed D.label G g α) (ha : a ∉ G.ends i) (θ : R → ℝ) :
    Commute (D.A a) (bundle α g θ i) := by
  have ht (z : Z) (hz : D.label z ∈ G.ends i) (x : (D.piece a).X) :
      z ≠ (D.piece a).p x := by
    rintro rfl
    exact ha (D.label_p a x ▸ hz)
  apply comm_bundle
  · intro r hr
    exact (away_bond _ _ (ht _ (h.at_ends hr).1) (ht _ (h.at_ends hr).2)).symm
  intro r hr
  exact (away_bond _ _ (ht _ (h.at_ends hr).2) (ht _ (h.at_ends hr).1)).symm

omit [Fintype ι] in
theorem untouched (h : Routed D.label G g α) (θ : R → ℝ) (i : ι) :
    Commute (bundle α g θ i) (D.total - D.pairH G i) := by
  rw [D.difference]
  exact Commute.sum_right _ _ _ fun _ ha => (D.spectator h (mem_sdiff.mp ha).2 θ).symm

omit [Fintype T] in
theorem away (h : Routed D.label G g α) (θ : R → ℝ) (i j : ι) (hij : i ∉ G.near j) :
    Commute (D.pairH G i) (bundle α g θ j) ∧
      Commute (bundle α g θ i) (bundle α g θ j) := by
  rw [← D.ends_sum]
  have hh : j ∉ G.near i := mt (G.cover.swap j i) hij
  exact ⟨Commute.sum_left _ _ _ fun _ ha => D.spectator h (G.away.mp hh _ ha) θ,
    h.separate hij θ⟩

end Layout


end Embed

end Exciton
