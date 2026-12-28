module

public import Exciton.DewAnchor
public import Exciton.FerryWindow

/-! A measured cost for local sources under simultaneous nonunitary conjugations. -/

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

open Expansion
variable {ρ : ℝ} {Y : Finset ι}


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
variable {z : ι → ℂ} {R₀ : ℝ}

def Overlay (j : Z → T) (d : ℕ) (M : Mat (Fock Z)) (L : ℝ) :=
  ∃ (I : Type) (_instI : Fintype I) (S : I → Finset T) (U : I → Mat (Fock Z)),
    M = ∑ i, U i ∧ (∀ i, Based j (S i) (U i)) ∧
    ∑ i, Real.exp (2*((S i).card*d:ℝ)) * ‖U i‖ ≤ L

include h

theorem act_local (hv : D.Anchored G V F) (hG : G.Degree d) (hp : Packed G.near J)
    (hz : ∀ i ∈ J, ‖z i‖*|t| ≤ focusRadius d γ b) (hm : Based D.label s M) :
    ‖actBy (D.rotorSum h J t z) M‖ ≤ Real.exp (2*(s.card*d:ℝ)) * ‖M‖ := by
  let E := incident G s
  have he : D.rotorSum h J t z = D.rotorSum h (J ∩ E) t z +
      D.rotorSum h (J \ E) t z := (sum_inter_add_sum_sdiff ..).symm
  have hc : Commute (D.rotorSum h (J ∩ E) t z) (D.rotorSum h (J \ E) t z) := by
    refine Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun k hk => ?_
    obtain ⟨hi',hi''⟩ := mem_inter.mp hi
    obtain ⟨hk',hk''⟩ := mem_sdiff.mp hk
    have he' := hp.far G.cover hi' hk' (fun hu => hk'' (hu ▸ hi''))
    exact ((((D.turns_comm h he').smul_left t).smul_left _).smul_right _).smul_right _
  have hf : Commute (D.rotorSum h (J \ E) t z) M := by
    refine Commute.sum_left _ _ _ fun i hi => ?_
    have hd : Disjoint (G.ends i) s := disjoint_left.mpr fun a ha hb =>
      (mem_sdiff.mp hi).2 (in_incident.mpr ⟨a,hb,ha⟩)
    exact ((D.anchored_comm h hv hm hd).smul_left _).smul_left _
  rw [he,act_extend hc hf]
  apply act_bound _ le_rfl
  apply (D.rotor_bound h (fun i hi => hz i (mem_inter.mp hi).1)).trans
  exact_mod_cast (card_le_card (show J ∩ E ⊆ E from inter_subset_right)).trans (incident_count hG s)

theorem act_overlay (hv : D.Anchored G V F) (hG : G.Degree d) (hp : Packed G.near J)
    (hz : ∀ i ∈ J, ‖z i‖*|t| ≤ focusRadius d γ b) (hm : Overlay D.label d M R₀) :
    ‖actBy (D.rotorSum h J t z) M‖ ≤ R₀ := by
  obtain ⟨I,instI,S,U,rfl,hu,hl⟩ := hm
  rw [act_sum]
  exact (norm_sum_le ..).trans ((sum_le_sum fun i _ => D.act_local h hv hG hp hz (hu i)).trans hl)

end Layout

end Embed

end Exciton
