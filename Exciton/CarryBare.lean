module

public import Exciton.CarryPart

/-! The canonical cut, the interacting exterior, and the heat of an array with specified contacts switched off. -/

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

omit [DecidableEq T] in
theorem bare_channel [Nonempty T] (hg : Proper g) (α : R → ι) (he : 0 ≤ β) (t : ℝ) :
    Spread.channel (D.thermal (bundle α g 0) β t) := by
  have hu := (D.piece (Classical.arbitrary T)).positive.repels
  intro R h s hs
  have hh := h.evolve (drive (D.assemble g t) U) (fun z => singleHop z z)
    hu.le (mul_nonneg hs he)
  rw [D.thermal_zero hg,atHalf_generator (D.proper hg t),smul_add,smul_smul,smul_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_real_one,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul]
  intro B
  rw [Matrix.smul_mul,trace_smul]
  exact smul_nonneg (Real.exp_pos _).le (hh B)

omit [Fintype T] [DecidableEq T] [Fintype Z] in
theorem section_carrier (Z : Type) [Fintype Z] [DecidableEq Z] (m : ℕ) :
    Carrier (sectionAt Z m m) := by
  rw [section_cross]
  exact basic _

def silence (α : R → ι) (J : Finset ι) (r : R) : ℝ := if α r ∈ J then 0 else 1

omit [Fintype T] [DecidableEq T] [Fintype ι] in
theorem mute_eq (g : Net Z R) (α : R → ι) (J : Finset ι) (θ : R → ℝ) :
    mute J (bundle α g θ) = bundle α (dial g (silence α J)) θ := by
  funext i
  rw [mute,bundle,bundle]
  have hh : ∀ r ∈ univ.filter (fun r => α r = i),
      link (dial g (silence α J)) θ r = (if i ∈ J then (0:ℝ) else 1) • link g θ r := by
    intro r hr
    rw [dial_link,silence,(mem_filter.mp hr).2]
  rw [sum_congr rfl hh,← Finset.smul_sum]
  split <;> simp

omit [DecidableEq T] in
theorem mute_channel [Nonempty T] (hg : Proper g) (α : R → ι) (he : 0 ≤ β)
    (t : ℝ) (J : Finset ι) :
    Spread.channel (D.thermal (mute J (bundle α g 0)) β t) := by
  rw [mute_eq]
  exact D.bare_channel (g:=dial g (silence α J)) hg α he t

end Layout

end Embed

end Exciton
