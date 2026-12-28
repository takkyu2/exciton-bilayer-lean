module

public import Exciton.TwinGuard
public import Exciton.KnobPrice
public import Exciton.IncidentNorm
public import Exciton.TimeChoice

/-! A finite set of weak contacts is replaced by its exact exchange operators in the full Fock space. -/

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
variable {J : Finset ι} {g' : Net Z R}


def mute (J : Finset ι) (V : ι → Mat (Fock Z)) (i : ι) := if i ∈ J then 0 else V i

def blend (G : Links T ι) (V : ι → Mat (Fock Z)) (J : Finset ι) (β t : ℝ) :=
  D.thermal (mute J V) β t + D.gain G V (β*t^2) J

omit [Fintype T] [DecidableEq T] [Fintype ι] [Fintype Z] [DecidableEq Z] in
theorem mute_adj (hv : ∀ i, (V i).IsHermitian) (J : Finset ι) (i : ι) :
    (mute J V i).IsHermitian := by
  unfold mute
  split
  · exact isHermitian_zero
  exact hv i

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem mute_sum (V : ι → Mat (Fock Z)) (J : Finset ι) :
    ∑ i, mute J V i = ∑ i ∉ J, V i := by
  simp [mute,sum_ite]
  exact sum_congr (by ext; simp) fun _ _ => rfl

theorem blend_self (G : Links T ι) (hv : ∀ i, (V i).IsHermitian) (J : Finset ι) (β t : ℝ) :
    (D.blend G V J β t).IsHermitian :=
  (D.thermal_adj (mute_adj hv J) β t).add (D.gain_adj G hv _ _)

theorem blend_keep (G : Links T ι) (hv : ∀ i, Commute (V i) (numberBlock Z m))
    (J : Finset ι) (β t : ℝ) : Commute (D.blend G V J β t) (sectionAt Z m m) := by
  have hh (i) : Commute (mute J V i) (numberBlock Z m) := by
    unfold mute
    split
    · exact Commute.zero_left _
    exact hv i
  apply Commute.add_left (D.thermal_section hh β t)
  rw [section_equal]
  exact (Commute.sum_left _ _ _ fun i _ => D.keep_second G m hv i).smul_left _

theorem blend_eq (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
    (J : Finset ι) (β t : ℝ) :
    D.blend G V J β t = (-β) • h.hybrid J t := by
  rw [blend,gain,thermal,bare,mute_sum,Parts.hybrid]
  simp only [smul_add,smul_smul,neg_mul]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype T] in
theorem gain_norm (G : Links T ι) (hg : D.uniform γ) (hv : ∀ i, ‖V i‖ ≤ b)
    (hj : J.card ≤ 2*d) (hx : 0 ≤ x) :
    ‖D.gain G V x J‖ ≤ x * ((2*d:ℕ) * (b^2/γ)) := by
  rw [gain,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left
    (local_sum_le (fun i => D.second_norm G hg (hv i)) (div_nonneg (sq_nonneg _) hg.1.le) hj) hx

end Layout

end Embed

end Exciton
