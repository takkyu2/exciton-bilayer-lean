module

public import Exciton.ChargeRatio
public import Exciton.PairSection

/-! Two-species reflection positivity for the assembled arrays at zero flux. -/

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

open Spread

omit [DecidableEq T] [Fintype T] [Fintype Z] [DecidableEq Z] in
theorem twist_zero (R : Type) : D.twist (0:R → ℝ) = 0 := by
  funext i
  cases i <;> rfl

omit [DecidableEq T] in
theorem thermal_zero (hg : Proper g) (α : R → ι) (β t : ℝ) :
    D.thermal (bundle α g 0) β t =
      β • (-atHalf (D.assemble g t) U) + (β*D.offset) • (1:Mat (Fock Z)) := by
  rw [thermal,bare,bundle_sum,D.centered hg,D.twist_zero,centeredFlow,neg_zero,
    ← atHalf,smul_sub,smul_smul,neg_mul,neg_smul (β*D.offset),sub_neg_eq_add,neg_smul,
    smul_neg]

omit [DecidableEq T] in
theorem heat_cone [Nonempty T] (hg : Proper g) (α : R → ι) (he : 0 ≤ β) (t : ℝ) :
    Positive (exp (D.thermal (bundle α g 0) β t)) := by
  have hu := (D.piece (Classical.arbitrary T)).positive.repels
  have hh := Spread.start.evolve (drive (D.assemble g t) U) (fun z => singleHop z z) hu.le he
  rw [Matrix.one_mul] at hh
  rw [D.thermal_zero hg,atHalf_generator (D.proper hg t),
    Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_real_one,Matrix.mul_smul,Matrix.mul_one]
  intro B
  rw [Matrix.smul_mul,trace_smul]
  exact smul_nonneg (Real.exp_pos _).le (hh B)

omit [DecidableEq T] in
theorem sector_mean [Nonempty T] (hg : Proper g) (α : R → ι) (he : 0 ≤ β)
    (t : ℝ) (m k : ℕ) :
    massOf (sectionAt Z m k) (D.thermal (bundle α g 0) β t) ≤
      (D.packet α g 0 m β t + D.packet α g 0 k β t)/2 :=
  mass_diagonal (D.thermal_adj (bundle_adj α g 0) β t) (D.heat_cone hg α he t) _ _

end Layout

end Embed

end Exciton
