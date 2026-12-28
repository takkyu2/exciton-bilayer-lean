module

public import Exciton.SubMean

/-! One compensating step outside an arbitrary invariant local condition. -/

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

structure Held (A Q : Mat (Fock Z)) (s : Finset T) : Prop where
  cut : Cut Q
  stable : Commute A Q
  number (n : ℕ) : Commute (sectionAt Z n n) Q
  remote (a : T) (ha : a ∉ s) (i j : D.Spin a) : Commute (D.unit a i j) Q

abbrev partAt (m : ℕ) (Q : Mat (Fock Z)) := sectionAt Z m m * Q

omit [Fintype T] [DecidableEq T] in
theorem Held.part {D : Layout T Z U} (h : D.Held M Q s) (n : ℕ) : Cut (partAt n Q) :=
  (section_cut ..).joint h.cut (h.number n)

theorem outer_transfer (hr : Routed D.label G g α)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (h : Small γ b C t d) (he : 0 ≤ β) (hK : Fintype.card (D.piece a).X ≤ K)
    (hq : D.Held (D.thermal (bundle α g 0) β t) Q s) (hs : a ∉ s) (y : ℝ) (m k : ℕ) :
    let A := D.thermal (bundle α g 0) β t
    (1+y)*mean A (partAt m Q) (D.movable m k a) ≤
      (K+1:ℝ)*(Real.exp y*massOf (partAt k Q) A + mean A (sectionAt Z m m) (D.bill a β γ C t)) := by
  intro A
  have ha := D.thermal_adj (bundle_adj α g 0) β t
  have hp := hq.part m
  have hc := D.thermal_keep α g 0 β t m
  have hh (j : D.Spin a) (hj : j ∈ D.ready m k a) :
      (1+y)*mean A (partAt m Q) (D.unit a j j) ≤
        Real.exp y*massOf (partAt k Q) A + mean A (sectionAt Z m m) (D.bill a β γ C t) := by
    obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
    have hx := shift_guard ha hp (hq.part k) (hc.mul_right hq.stable)
      (D.one_norm a i j) (move_sector (D.reach_full i j hi) hq.cut (hq.remote a hs i j)
        (hq.number m).symm) (D.tangent_guard hr 0 hd hb hw h he a i j) y
    rw [D.unit_star,D.unit_times,ite_eq_left rfl] at hx
    exact hx.trans (add_le_add le_rfl (restrict_mean ha (section_cut ..) hq.cut hc hq.stable
      (hq.number m) (D.bill_ge a he hg.1 C t)))
  rw [movable,map_sum,Finset.mul_sum]
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast D.ready_card hK m k)
    (add_nonneg (mul_nonneg (Real.exp_pos _).le (mass_ge (hq.part k) ha))
      (mean_ge ha (section_cut ..) (D.bill_ge a he hg.1 C t)))

end Layout

end Embed

end Exciton
