module

public import Exciton.SectionSum

/-! The trace with linear walls on both particle numbers costs at most nine canonical traces. -/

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

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

omit [DecidableEq T] in
theorem zero_conserves (hg : Proper g) (α : R → ι) (β t : ℝ) :
    Conserves counts (D.thermal (bundle α g 0) β t) := by
  rw [D.thermal_zero hg]
  exact ((atHalf_conserves (D.proper hg t) U).neg.smul _).add ((Conserves.one _).smul _)

theorem soft_cap [Nonempty T] (hr : Routed D.label G g α)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hβ : 0 < β) (ht : |t| ≤ weakRadius p K γ b d) (hc : winter p K γ ≤ β)
    (hm : D.margin m p) :
    (exp (D.thermal (bundle α g 0) β t +
      source Z (taxBoth m (fare p K d β γ b t + 1) 0))).trace.re ≤
        9 * D.packet α g 0 m β t := by
  let e (n : ℕ) := Real.exp (-|(n:ℝ)-m|)
  let J := D.packet α g 0 m β t
  have hj : 0 ≤ J := mass_ge (section_cut ..) (D.thermal_adj (bundle_adj α g 0) β t)
  let R' := Finset.range (m+1+Fintype.card Z)
  rw [sector_sum _ m]
  calc
    _ ≤ ∑ n ∈ R', ∑ k ∈ R', e n * (e k * J) := by
      refine sum_le_sum fun n _ => sum_le_sum fun k _ => ?_
      rw [source_mass (source_comm (D.zero_conserves hr.proper α β t) _)]
      refine (mul_le_mul_of_nonneg_left
        (D.two_counts hr hd hb hw hg hK hβ ht hc hm n k) (Real.exp_pos _).le).trans ?_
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

end Layout

end Embed

end Exciton
