module

public import Exciton.PhysicalNet

/-! Two-sided canonical partition comparison in the actual bilayer for any finite network of islands. -/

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

omit [DecidableEq T] in
theorem block_eq (hg : Proper g) (t : ℝ) (θ : R → ℝ) (m : ℕ) :
    corner (slot m) (D.total + t • ∑ i, bundle α g θ i) =
      H (D.assemble g t) m U (D.twist θ) (-(D.twist θ)) - D.offset • 1 := by
  rw [bundle_sum,D.centered hg]
  exact closed (slot_unit m) ((through_flow (D.proper hg t) m U _).sub (Through.one.real _))

omit [DecidableEq T] in
theorem partition_eq (hg : Proper g) (t β : ℝ) (θ : R → ℝ) (m : ℕ) :
    sumHeat β (corner (slot m) (D.total + t • ∑ i, bundle α g θ i)) =
      Real.exp (β * D.offset) * Exciton.Z (D.assemble g t) m U β (D.twist θ) (-(D.twist θ)) := by
  rw [D.block_eq hg,sumHeat,smul_sub,smul_smul,neg_mul,neg_smul (β * _),sub_neg_eq_add,
    trace_offset]
  rfl

/-- No hypothesis on a many-body projector, effective interaction or sector estimate.
    The gap threshold only involves the chosen finite isolated graphs. -/
theorem pressure (h : Routed D.label G g α) (θ : R → ℝ) (hd : G.Degree d)
    (hg : D.uniform γ) (hb : 0 ≤ b) (hw : Bound α g b) (m : ℕ)
    (ht : |t| ≤ 1) (hr : 2*(2*b/γ)*↑(2*d)*|t| ≤ 1/2) (he : 0 ≤ β) :
    let Z₀ := Exciton.Z (D.assemble g t) m U β (D.twist θ) (-(D.twist θ))
    let Z₁ := D.reducedZ G (bundle α g θ) m β t
    let r := β * (Fintype.card ι * remainder b γ (2*d) t)
    let η := fraction b γ d (2*d) t
    Real.exp (-r) * Z₁ (1+η) ≤ Real.exp (β * D.offset) * Z₀ ∧
      Real.exp (β * D.offset) * Z₀ ≤ Real.exp r * Z₁ (1-η) := by
  have hp := D.compare h θ hd hg hb hw m ht hr he
  rw [D.partition_eq h.proper] at hp
  exact hp

end Layout


end Embed

end Exciton
