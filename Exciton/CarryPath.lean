module

public import Exciton.CarryGain

/-! Picking a prescribed product of virtual exchanges while retaining the interacting exterior heat and the canonical projector. -/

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

theorem isolated_unit (hr : Routed D.label G g α) (ha : a ∈ s)
    (i j : D.Spin a) (β t : ℝ) :
    Commute (D.thermal (mute (incident G s) (bundle α g 0)) β t) (D.unit a i j) := by
  rw [thermal,bare,mute_sum]
  refine ((D.unit_total a i j).add_left ((Commute.sum_left _ _ _ fun e he =>
    (D.remote_bundle hr ?_ (atom (D.piece a).positive i j) 0).symm).smul_left _)).smul_left _
  exact fun hn => (mem_sdiff.mp he).2 (in_incident.mpr ⟨a,ha,hn⟩)

theorem isolated_gain (hr : Routed D.label G g α)
    (hc : D.concord G g α J) (hs : footprint G J ⊆ s) (β t x : ℝ) :
    Commute (D.thermal (mute (incident G s) (bundle α g 0)) β t)
      (D.gain G (bundle α g 0) x J) := by
  apply Commute.smul_right
  refine Commute.sum_right _ _ _ fun i hi => ?_
  obtain ⟨u,hu⟩ := hc i hi
  rw [D.site_form hr hu (zero_phases _ _ _ _ _),joinOp]
  have hf : G.ends i ⊆ s := fun _ ha => hs (mem_biUnion.mpr ⟨i,hi,ha⟩)
  refine Commute.sum_right _ _ _ fun l _ => Commute.sum_right _ _ _ fun r _ => ?_
  exact ((D.isolated_unit hr (hf (by simp [Links.ends] : G.l i ∈ G.ends i)) _ _ β t).mul_right
    (D.isolated_unit hr (hf (by simp [Links.ends] : G.r i ∈ G.ends i)) _ _ β t)).smul_right _

theorem path_lower [Nonempty T] (hr : Routed D.label G g α)
    (hc : D.concord G g α (incident G s)) (hs : footprint G J ⊆ s) (hb : 0 ≤ β)
    (hN : Carrier N)
    (hM : Part M ((D.gain G (bundle α g 0) (β*t^2) J)^n)) (m : ℕ) :
    let V := bundle α g 0
    let P := sectionAt Z m m
    (n.factorial:ℝ)⁻¹ *
        (exp (D.thermal (mute (incident G s) V) β t) * M * (P*N)).trace.re ≤
      (exp (D.blend G V (incident G s) β t) * P * N).trace.re := by
  intro V P
  have hj : J ⊆ incident G s := by
    intro i hi
    have hl : G.l i ∈ G.ends i := by simp [Links.ends]
    exact in_incident.mpr ⟨_,hs (mem_biUnion.mpr ⟨i,hi,hl⟩),hl⟩
  have he : D.concord G g α J := fun i hi => hc i (hj hi)
  have hf := (section_carrier Z m).mul hN
  rw [Matrix.mul_assoc _ P N]
  exact (pick (D.mute_channel hr.proper α hb t _) (D.carry_gain hr he
    (show 0 ≤ β*t^2 by positivity)) (D.isolated_gain hr he hs β t _) hf n hM.2).trans
    (D.trim hr hc hb t hj hf)

end Layout

end Embed

end Exciton
