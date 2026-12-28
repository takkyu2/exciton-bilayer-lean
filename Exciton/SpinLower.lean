module

public import Exciton.LowSelect
public import Exciton.HeatSelect
public import Exciton.KeepSecond

/-! A bound from below by the canonical interacting spin partition function alone. -/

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
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}

theorem reduced_low (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (m : ℕ) (β t c : ℝ) :
    D.spinZ m (D.network G g α δ ϕ) (β*t^2) ≤
      D.reducedZ G (bundle α g θ) m β t c := by
  have he := (D.corrected_action h hθ t c).low_trace m β
  simp only [spinZ,smul_smul,neg_mul] at he
  rw [spinZ,← he]
  exact subspace_le (slot_unit m) (D.corrected_keep G m (keep_bundle m α g θ) t c)
    (D.corrected_self G (bundle_adj _ _ _) t c) (D.low_cut m) (D.low_in m) β

theorem spin_lower (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hd : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hw : Bound α g b) (m : ℕ)
    (ht : |t| ≤ hoppingRadius γ b d) (he : 0 ≤ β) :
    Real.exp (-(β * (Fintype.card ι * remainder b γ (2*d) t))) *
      D.spinZ m (D.network G g α δ ϕ) (β*t^2) ≤
      Real.exp (β * D.offset) * Exciton.Z (D.assemble g t) m U β (D.twist θ) (-(D.twist θ)) := by
  obtain ⟨hu,hr,_⟩ := radius_le hg.1 hb ht
  exact (mul_le_mul_of_nonneg_left (D.reduced_low h hθ m β t _) (Real.exp_pos _).le).trans
    (D.pressure h θ hd hg hb hw m hu hr he).1

end Layout


end Embed

end Exciton
