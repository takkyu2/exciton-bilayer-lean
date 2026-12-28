module

public import Exciton.ChargeControl
public import Exciton.SoftCap

/-! Two species at unequal counts and a soft constraint on the whole Fock space. -/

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

variable {A : Mat (Fock Z)}

namespace ChargeControl
variable {D} (q : D.ChargeControl A β γ C t K)
include q

theorem two [Nonempty T] (ha : Spread.Positive (exp A))
    (hs : 2*((p:ℝ)*K) * amount K β γ C t ≤ β*(γ/2))
    (hm : D.margin m p) (n k : ℕ) :
    massOf (sectionAt Z n k) (A) ≤
      Real.exp (moveCost p K (amount K β γ C t) * (|(n:ℝ)-m|+|(k:ℝ)-m|)) * massOf (sectionAt Z m m) A := by
  have hz : 0 ≤ amount K β γ C t := amount_ge K q.temp.le q.gap C t
  have hp : 0 ≤ massOf (sectionAt Z m m) A :=
    mass_ge (section_cut ..) (q.adj)
  have hq (j : ℕ) (hj : |(j:ℝ)-m| ≤ |(n:ℝ)-m|+|(k:ℝ)-m|) :
      massOf (sectionAt Z j j) A ≤
        Real.exp (moveCost p K (amount K β γ C t) * (|(n:ℝ)-m|+|(k:ℝ)-m|)) * massOf (sectionAt Z m m) A :=
    (q.ratio hs hm j).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj
        (show 0 ≤ moveCost p K (amount K β γ C t) by unfold moveCost; positivity))) hp)
  refine (mass_diagonal q.adj ha n k).trans ?_
  linarith only [hq n (le_add_of_nonneg_right (abs_nonneg _)),hq k (le_add_of_nonneg_left (abs_nonneg _))]

theorem wall [Nonempty T] (ha : Spread.Positive (exp A))
    (hs : 2*((p:ℝ)*K) * amount K β γ C t ≤ β*(γ/2))
    (hf : ∀ f, Commute A (Thermal.source Z f))
    (hm : D.margin m p) :
    (exp (A +
      source Z (taxBoth m (moveCost p K (amount K β γ C t) + 1) 0))).trace.re ≤
        9 * massOf (sectionAt Z m m) A := by
  let e (n : ℕ) := Real.exp (-|(n:ℝ)-m|)
  let J := massOf (sectionAt Z m m) A
  have hj : 0 ≤ J := mass_ge (section_cut ..) (q.adj)
  let R' := Finset.range (m+1+Fintype.card Z)
  rw [sector_sum _ m]
  calc
    _ ≤ ∑ n ∈ R', ∑ k ∈ R', e n * (e k * J) := by
      refine sum_le_sum fun n _ => sum_le_sum fun k _ => ?_
      rw [source_mass (hf _)]
      refine (mul_le_mul_of_nonneg_left
        (q.two ha hs hm n k) (Real.exp_pos _).le).trans ?_
      dsimp only [e,J,taxBoth]
      rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
      apply le_of_eq
      congr 2
      ring
    _ ≤ 9 * J := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      have hs : ∑ j ∈ R', e j ≤ 3 := geometric_three m _
      have hp : 0 ≤ ∑ j ∈ R', e j := sum_nonneg fun j _ => (Real.exp_pos _).le
      nlinarith only [mul_le_mul_of_nonneg_right (mul_self_le_mul_self hp hs) hj]

end ChargeControl
end Layout

end Embed

end Exciton
