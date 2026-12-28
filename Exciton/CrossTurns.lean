module

public import Exciton.ResidueGuard

/-! An exterior exchange is changed by at most one of the selected rotations. -/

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

def rotorSum (J : Finset ι) (t : ℝ) (z : ι → ℂ) :=
  ∑ i ∈ J, z i • (t • h.generator i)

include h

theorem rotor_bound (hz : ∀ i ∈ J, ‖z i‖*|t| ≤ focusRadius d γ b) :
    ‖D.rotorSum h J t z‖ ≤ J.card := by
  refine (norm_sum_le ..).trans ((sum_le_sum fun i hi => D.small_turn h (hz i hi) i).trans ?_)
  simp

theorem rotor_mute (hd : Disjoint B J) (t : ℝ) (z : ι → ℂ) :
    D.rotorSum (D.muted_parts h B) J t z = D.rotorSum h J t z := by
  apply sum_congr rfl
  intro i hi
  simp only [Parts.generator,mute,ite_eq_right (disjoint_right.mp hd hi)]
theorem rotor_cross (hp : Packed G.near J) (hg : D.uniform γ)
    (hz : ∀ i ∈ J, ‖z i‖*|t| ≤ focusRadius d γ b) (j : ι) :
    ‖actBy (D.rotorSum h J t z) (D.second G V j)‖ ≤ Real.exp 2 * (b^2/γ) := by
  have he : D.rotorSum h J t z = D.rotorSum h (J ∩ G.near j) t z +
      D.rotorSum h (J \ G.near j) t z := (sum_inter_add_sum_sdiff ..).symm
  have hc : Commute (D.rotorSum h (J ∩ G.near j) t z) (D.rotorSum h (J \ G.near j) t z) := by
    refine Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun k hk => ?_
    obtain ⟨hi',hi''⟩ := mem_inter.mp hi
    obtain ⟨hk',hk''⟩ := mem_sdiff.mp hk
    have he' := hp.far G.cover hi' hk' (fun hu => hk'' (hu ▸ hi''))
    exact ((((D.turns_comm h he').smul_left t).smul_left _).smul_right _).smul_right _
  have hf : Commute (D.rotorSum h (J \ G.near j) t z) (D.second G V j) := by
    refine Commute.sum_left _ _ _ fun i hi => ?_
    obtain ⟨ha,hb⟩ := h.apart (mem_sdiff.mp hi).2
    exact ((D.second_comm G V j ha hb).smul_left _).smul_left _
  rw [he,act_extend hc hf]
  have ha : ‖D.rotorSum h (J ∩ G.near j) t z‖ ≤ 1 :=
    (D.rotor_bound h (fun i hi => hz i (mem_inter.mp hi).1)).trans
      (by exact_mod_cast hp.one G.cover j)
  simpa only [mul_one] using act_bound ha (D.second_norm G hg (h.bounded j))

theorem rotor_gain (hp : Packed G.near J) (hg : D.uniform γ)
    (hz : ∀ i ∈ J, ‖z i‖*|t| ≤ focusRadius d γ b) (B : Finset ι) (hx : 0 ≤ x) :
    ‖actBy (D.rotorSum h J t z) (D.gain G V x B)‖ ≤ B.card*(x*(Real.exp 2*(b^2/γ))) := by
  rw [gain,act_real,act_sum,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hx]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
    (sum_le_sum fun i _ => D.rotor_cross h hp hg hz i)) hx).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

end Layout

end Embed

end Exciton
