module

public import Exciton.FrozenReserve

/-! Summed transition estimate, paying all defects from the unconditioned canonical ensemble. -/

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

variable {Q : Mat (Fock Z)}
theorem held_transfers (hr : Routed D.label G g α)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (h : Small γ b C t d) (he : 0 ≤ β) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hl : D.first ≤ m) (hu : m ≤ D.last) (hq : D.Held (D.thermal (bundle α g 0) β t) Q s) (y : ℝ) (k : ℕ) :
    let A := D.thermal (bundle α g 0) β t
    (1+y) * mean A (partAt m Q) (D.reserve m k s) ≤ (K+1:ℝ) *
      (Fintype.card T * (Real.exp y * massOf (partAt k Q) A +
        2 * amount K β γ C t * D.packet α g 0 m β t)) := by
  intro A
  have ha := D.thermal_adj (bundle_adj α g 0) β t
  rw [reserve,map_sum,Finset.mul_sum]
  refine (sum_le_sum (s:=univ \ s) fun a ha =>
    D.outer_transfer hr hd hb hw hg h he (hK a) hq (mem_sdiff.mp ha).2 y m k).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => ?_).trans ?_
  · exact mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (Real.exp_pos _).le (mass_ge (hq.part k) ha))
        (mean_ge ha (section_cut ..) (D.bill_ge a he hg.1 C t)))
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,D.bill_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc := D.fault_density hr 0 hd hb hw hg h he hK hl hu
  have hp : 0 ≤ D.packet α g 0 m β t := zero_le_one.trans (D.packet_one hr 0 hl hu β t)
  have hh : β*toll γ C t ≤ amount K β γ C t := le_add_of_nonneg_left (by positivity)
  have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hp)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card T))
  change β*(γ/2) * D.bad m A ≤ _ at hc
  change _ + (β*(γ/2) * D.bad m A + (Fintype.card T:ℝ) * (β*toll γ C t * D.packet α g 0 m β t)) ≤ _
  linarith only [hc,hs]

end Layout

end Embed

end Exciton
