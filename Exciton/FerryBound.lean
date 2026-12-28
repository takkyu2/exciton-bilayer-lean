module

public import Exciton.FerryPhysical
public import Exciton.FerryInner

/-! Lower estimate for the original canonical correlator from a specified transfer on a finite connected patch. -/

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

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem path_bound [Nonempty T] (hac : a ≠ c) (ha : a ∉ s) (hc : c ∉ s)
    (h₁ : (e a).val = (f a).val+1) (h₂ : (e c).val = (f c).val+1)
    (x : (D.piece a).X) (y : (D.piece c).X)
    (hw : 0 ≤ w)
    (hM : Part (w • D.carryAlong f e a c s) ((D.gain G (bundle α g 0) (β*t^2) J)^k))
    (hn : (insert a (insert c s)).card ≤ n)
    (hs : 2*(p*K)*n ≤ Fintype.card T) (he : affordable p K d γ b β t (n*(K+1)))
    (hcol : D.concord G g α (incident G (insert a (insert c s))))
    (hj : footprint G J ⊆ insert a (insert c s))
    (hi : (incident G (insert a (insert c s))).card ≤ 2*d)
    (ht : |t| ≤ focusRadius d γ b) (hz : t ≠ 0) :
    (k.factorial:ℝ)⁻¹ * w * (D.reading f e a c x y).re * patternFloor p K d γ b (β*t^2) n -
        focusSlope p K d γ b (β*t^2) * |t| ≤
      (Exciton.G (D.assemble g t) m U β 0 ((D.piece a).p x) ((D.piece c).p y)).re := by
  obtain ⟨hl,hu⟩ := D.margin_in q.inside
  have hp := lt_of_lt_of_le zero_lt_one (D.packet_one q.route 0 hl hu β t)
  have hf := q.frozen_mass hn hs he (D.arrival f e c)
  have hr := D.path_lower q.route hcol hj q.temp.le
    (observe_positive ((D.piece a).p x) ((D.piece c).p y)) hM m
  have hm := q.equal_patch hi ht hz (observe_norm ((D.piece a).p x) ((D.piece c).p y))
  have hl' := (abs_le.mp ((Complex.abs_re_le_norm _).trans hm)).1
  dsimp only at hr
  rw [Matrix.mul_smul,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,
    D.read_flow f e q.route hac ha hc h₁ h₂ x y m β t] at hr
  rw [Complex.sub_re,D.read_physical q.route.proper α m (D.margin_fits q.inside)] at hl'
  have hd := (Complex.pos_iff.mp (D.reading_pos f e h₁ h₂ x y)).1
  have hv := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ (k.factorial:ℝ)⁻¹ * w * (D.reading f e a c x y).re by positivity)
  apply le_of_mul_le_mul_right _ hp
  unfold targetCut at hr
  linarith only [hv,hr,hl']

end Budget
end Layout

end Embed

end Exciton
