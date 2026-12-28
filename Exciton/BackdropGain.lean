module

public import Exciton.Backdrop
public import Exciton.BlendControl
public import Exciton.FerryWindow

/-! Exchanges away from the footprint remain fixed under complex rotations. -/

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

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)

variable {z : ι → ℂ}

open Expansion

omit [Fintype ι] in
theorem gain_subset (G : Links T ι) (hv : ∀ i, (V i).IsHermitian)
    (hx : 0 ≤ x) (hi : I ⊆ J) : D.gain G V x I ≤ D.gain G V x J := by
  have he : D.gain G V x (J \ I) + D.gain G V x I = D.gain G V x J := by
    rw [gain,gain,gain,← smul_add,sum_sdiff hi]
  exact (le_add_of_nonneg_left (D.gain_pos G hv hx _)).trans_eq he

theorem gain_idle (hr : Routed D.label G g α) (θ : R → ℝ) (x : ℝ)
    (hd : Disjoint I (incident G s)) : D.Idle s (D.gain G (bundle α g θ) x I) := by
  intro a ha M
  refine (Commute.sum_right _ _ _ fun i hi => D.remote_second hr ?_ M θ).smul_right _
  exact fun he => disjoint_left.mp hd hi (in_incident.mpr ⟨a,ha,he⟩)

include h

theorem idle_rotate (hj : J ⊆ F) (hi : Disjoint I (incident G (footprint G F)))
    (t x : ℝ) (z : ι → ℂ) :
    Commute (D.rotorSum h J t z) (D.gain G V x I) := by
  refine Commute.sum_left _ _ _ fun j hj' => (Commute.sum_right _ _ _ fun i hi' => ?_).smul_right _
  have ha : j ∉ G.near i := by
    apply (G.away).mpr
    intro a hai haj
    exact disjoint_left.mp hi hi' (in_incident.mpr
      ⟨a,mem_biUnion.mpr ⟨j,hj hj',haj⟩,hai⟩)
  obtain ⟨h₁,h₂⟩ := h.apart ha
  exact ((D.second_comm G V i h₁ h₂).smul_left t).smul_left _

def marginCount (d n : ℕ) := (2*d+1)*n

omit h [Fintype T] in
theorem at_margin (hd : G.Degree d) (F B : Finset ι) :
    (B ∩ incident G (footprint G F)).card ≤ marginCount d F.card := by
  have hf : (footprint G F).card ≤ 2*F.card := by
    refine (card_biUnion_le ..).trans ?_
    simp [Links.ends,G.proper,mul_comm]
  unfold marginCount
  refine (card_le_card inter_subset_right).trans ((incident_count hd _).trans
    ((Nat.mul_le_mul_right d hf).trans ?_))
  nlinarith

theorem rotate_split (hj : J ⊆ F) (B : Finset ι) (t x : ℝ) (z : ι → ℂ) :
    let L := incident G (footprint G F)
    actBy (D.rotorSum h J t z) (D.gain G V x B) =
      actBy (D.rotorSum h J t z) (D.gain G V x (B ∩ L)) + D.gain G V x (B \ L) := by
  intro L
  have he : D.gain G V x B = D.gain G V x (B ∩ L) + D.gain G V x (B \ L) := by
    rw [gain,gain,gain,← smul_add,sum_inter_add_sum_sdiff]
  rw [he,act_add,act_trivial (D.idle_rotate h hj sdiff_disjoint t x z)]

end Layout

end Embed

end Exciton
