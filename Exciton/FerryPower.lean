module

public import Exciton.FerryRoute

/-! A microscopic lower estimate for each prescribed simple path, including the explicit local replacement error. -/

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
variable (f e : D.Config) {J : Finset ι}

omit [Fintype T] in
theorem lane_power (hr : Routed D.label G g α) (ht : D.concord G g α (incident G s))
    (hx : 0 ≤ x) {F : Finset T}
    (h : Route (D.lane f e G g α w) a c F n)
    (hs : insert a (insert c F) ⊆ s) :
    Part ((x*w)^n • D.carryAlong f e a c F)
      ((D.gain G (bundle α g 0) x (within G s))^n) := by
  induction h with
  | @direct c h he =>
    rw [pow_one,pow_one,carryAlong,D.units_empty,Matrix.mul_one]
    exact D.lane_part f e hr ht h (hs (by simp)) (hs (by simp)) hx
  | @extend l c F n h he hc ih =>
    have ha := h.simple
    simp only [mem_insert,not_or] at hc
    have hp := D.lane_part f e hr ht he (hs (by simp)) (hs (by simp)) hx
    have hh := hp.mul (ih (by intro z hz; apply hs; simp only [mem_insert] at hz ⊢; tauto))
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      D.carry_join f e ha.1 (Ne.symm hc.1) (Ne.symm hc.2.1) ha.2.2.1,← pow_succ',← pow_succ'] at hh
    exact hh

theorem route_lower [Nonempty T] (q : D.Budget G α g m p K d γ b β t)
    (h : Route (D.lane f e G g α w) a c s k)
    (h₁ : (e a).val = (f a).val+1) (h₂ : (e c).val = (f c).val+1)
    (x : (D.piece a).X) (y : (D.piece c).X)
    (hw : 0 ≤ w) (hn : k+1 ≤ n)
    (hs : 2*(p*K)*n ≤ Fintype.card T) (he : affordable p K d γ b β t (n*(K+1)))
    (hcol : D.concord G g α (incident G (insert a (insert c s))))
    (hi : (incident G (insert a (insert c s))).card ≤ 2*d)
    (ht : |t| ≤ focusRadius d γ b) (hz : t ≠ 0) :
    (k.factorial:ℝ)⁻¹ * (β*t^2*w)^k * (D.reading f e a c x y).re *
        patternFloor p K d γ b (β*t^2) n - focusSlope p K d γ b (β*t^2) * |t| ≤
      (Exciton.G (D.assemble g t) m U β 0 ((D.piece a).p x) ((D.piece c).p y)).re := by
  obtain ⟨hac,ha,hc,hk⟩ := h.simple
  have hβ := q.temp
  exact Budget.path_bound f e q hac ha hc h₁ h₂ x y (show 0 ≤ (β*t^2*w)^k by positivity)
    (D.lane_power f e q.route hcol (show 0 ≤ β*t^2 by positivity) h (Subset.refl _)) (hk.le.trans hn) hs he
    hcol (within_inside G _) hi ht hz

end Layout

end Embed

end Exciton
