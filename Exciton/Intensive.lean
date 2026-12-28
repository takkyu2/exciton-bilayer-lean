module

public import Exciton.FactorBill
public import Exciton.EdgeBudget

/-! Two-sided intensive reduction for the actual canonical bilayer at fixed exchange temperature. -/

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
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

theorem spin_pressure [Nonempty T] (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hd : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hw : Bound α g b)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (hm : D.margin m p)
    (hx : 0 < x) (he : β*t^2=x) (ht : |t| ≤ spinRadius p K x b γ d) :
    let z := Real.exp (β * D.offset) * Exciton.Z (D.assemble g t) m U β (D.twist θ) (-(D.twist θ))
    let s := D.spinZ m (D.network G g α δ ϕ) x
    let r := (Fintype.card T:ℝ) * (slope p K x b γ d * |t|)
    Real.exp (-r) * s ≤ z ∧ z ≤ Real.exp r * s := by
  obtain ⟨hh,_,hc⟩ := scale_choice hx he ht
  have hp := (exchange_scale hx he).1.le
  have hl := D.spin_lower h hθ hd hg hb hw m hh hp
  have hu := D.spin_upper h hθ hd hg hb hw hK hm hh hp (show 0 ≤ 1/|t| by positivity)
    (by rwa [he])
  rw [he] at hl hu
  have hm' := D.spinZ_ge h hθ m x
  have hr := rate_ge p K x b γ d
  have hn := edge_error hd he hx hg.1 hb
  have heq : (Fintype.card T:ℝ)*(slope p K x b γ d * |t|) =
      Fintype.card T*(x*d*overhead (2*b/γ) b (2*d)*|t|) +
        (Fintype.card T*((4:ℝ)^K*|t|) + Fintype.card T*(4*rate p K x b γ d*|t|)) := by
    unfold slope
    ring
  dsimp only
  rw [heq]
  constructor
  · refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) hm').trans hl
    exact hn.trans (le_add_of_nonneg_right (by positivity))
  rw [Real.exp_add,Real.exp_add,mul_assoc (Real.exp _),mul_assoc (Real.exp _)]
  refine hu.trans (mul_le_mul (Real.exp_le_exp.mpr hn) ?_ ?_ (Real.exp_pos _).le)
  · exact mul_le_mul (defect_bill hx he ht _) (mul_le_mul_of_nonneg_right
      (rate_bill hx he p K b γ d Fintype.card_pos) hm') (by positivity) (Real.exp_pos _).le
  exact mul_nonneg (pow_nonneg (defectCost_pos _ _ _ _).le _) (by positivity)

end Layout

end Embed

end Exciton
