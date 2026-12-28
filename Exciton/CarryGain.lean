module

public import Exciton.CarryBare
public import Exciton.CarryEvent

/-! Exact lower comparisons with the heat outside an arbitrary aligned set of contacts. -/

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

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

open Kraus
variable {J : Finset ι}

omit [Fintype T] [Fintype ι] in
theorem carry_second (hr : Routed D.label G g α) (hc : D.matched G g α i u) :
    Carrier (-D.second G (bundle α g 0) i) := by
  rw [D.site_form hr hc (zero_phases _ _ _ _ _),joinOp]
  simp only [← Finset.sum_neg_distrib,← neg_smul]
  exact Kraus.all fun s _ => Kraus.all fun r _ =>
    (D.carry_event G i s r).weight (D.score_sign hc s r)

omit [Fintype T] [Fintype ι] in
theorem carry_gain (hr : Routed D.label G g α) (hc : D.concord G g α J) (hx : 0 ≤ x) :
    Carrier (D.gain G (bundle α g 0) x J) := by
  rw [gain,neg_smul x,← smul_neg x,← Finset.sum_neg_distrib]
  refine (Kraus.all fun i hi => ?_).scale hx
  obtain ⟨u,hu⟩ := hc i hi
  exact D.carry_second hr hu

omit [Fintype T] [Fintype ι] in
theorem event_part (hr : Routed D.label G g α) (hc : D.concord G g α J) (hx : 0 ≤ x)
    (hi : i ∈ J) (hu : D.matched G g α i u) (s r : D.Ends G i) :
    Part (x • (-(D.spinMatrix G g α i u 0) s r) • D.event G i s r)
      (D.gain G (bundle α g 0) x J) := by
  rw [gain,neg_smul x,← smul_neg x,← Finset.sum_neg_distrib]
  apply Part.scale _ hx
  apply (D.one_second hr hu s r).trans
  refine chosen (f:=fun j => -D.second G (bundle α g 0) j) ?_ hi
  intro j hj
  obtain ⟨v,hv⟩ := hc j hj
  exact D.carry_second hr hv

theorem blend_channel [Nonempty T] (hr : Routed D.label G g α)
    (hc : D.concord G g α J) (hb : 0 ≤ β) (t : ℝ) :
    Spread.channel (D.blend G (bundle α g 0) J β t) :=
  plus (D.mute_channel hr.proper α hb t J) (D.carry_gain hr hc (by positivity))

theorem trim [Nonempty T] (hr : Routed D.label G g α) (hc : D.concord G g α J)
    (hb : 0 ≤ β) (t : ℝ) {F : Finset ι} (hf : F ⊆ J)
    (hN : Carrier N) :
    (exp (D.thermal (mute J (bundle α g 0)) β t +
        D.gain G (bundle α g 0) (β*t^2) F) * N).trace.re ≤
      (exp (D.blend G (bundle α g 0) J β t) * N).trace.re := by
  apply deeper (D.mute_channel hr.proper α hb t J) _ hN
  simp only [gain,neg_smul,← smul_neg,← Finset.sum_neg_distrib]
  refine Part.scale (Kraus.subset ?_ hf) (by positivity)
  intro j hj
  obtain ⟨v,hv⟩ := hc j hj
  exact D.carry_second hr hv

end Layout

end Embed

end Exciton
