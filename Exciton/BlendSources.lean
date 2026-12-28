module

public import Exciton.MarkedExchange
public import Exciton.CarryGain
public import Exciton.EdgeBudget

/-! Adding a field depending on both numbers to a background with arbitrary exchanges. -/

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

variable {f : ℝ → ℝ → ℝ}

omit [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq Z] [Fintype Z] in
theorem cut_bound (hw : Bound α g b) (J : Finset ι) : Bound α (dial g (silence α J)) b := by
  intro i
  have hr := sum_le_sum (s := univ.filter fun e => α e = i) (fun r _ =>
    mul_le_of_le_one_left (abs_nonneg (g.amp r))
      (show |silence α J r| ≤ 1 by unfold silence; split <;> simp))
  simp only [dial,abs_mul]
  linarith [hw i]

omit [DecidableEq T] in
theorem individual_field (a : T) (f : ℝ → ℝ → ℝ) :
    Commute (D.A a) (Thermal.source Z f) := by
  apply Thermal.source_comm
  have hh (b : Bool) : Commute (D.A a) (species (Magnet.mass Z) b) := by
    rw [← D.sizes]
    exact Commute.sum_right _ _ _ fun j _ => D.energy_size a j b
  intro i j he
  have hl (b : Bool) : kind b j = kind b i := by
    have ht := congrArg (fun M => M i j) (hh b).eq
    rw [species_diag,mul_diagonal,diagonal_mul,mul_comm] at ht
    exact_mod_cast mul_right_cancel₀ he ht
  exact Prod.ext (hl false).symm (hl true).symm

include D in
omit [DecidableEq T] in
theorem edge_field (hg : Proper g) (α : R → ι) (i : ι) (f : ℝ → ℝ → ℝ) :
    Commute (bundle α g 0 i) (Thermal.source Z f) := by
  have he : D.thermal (mute {i} (bundle α g 0)) 1 1 -
      D.thermal (bundle α g 0) 1 1 = bundle α g 0 i := by
    rw [thermal,thermal,bare,bare,mute_sum,← sum_sdiff (subset_univ ({i}:Finset ι)),sum_singleton]
    module
  rw [← he,mute_eq]
  exact Thermal.source_comm ((D.zero_conserves (g:=dial g _) hg α _ _).sub (D.zero_conserves hg α _ _)) _

theorem blend_source (hg : Proper g) (G : Links T ι) (α : R → ι)
    (J : Finset ι) (β t : ℝ) (f : ℝ → ℝ → ℝ) :
    Commute (D.blend G (bundle α g 0) J β t) (Thermal.source Z f) := by
  rw [blend,mute_eq]
  apply Commute.add_left (Thermal.source_comm (D.zero_conserves (g:=dial g _) hg _ _ _) _)
  refine (Commute.sum_left _ _ _ fun i _ => ?_).smul_left _
  exact (D.second_comm G (bundle α g 0) i
    ((D.individual_field _ f).add_left (D.individual_field _ f)).symm
    (D.edge_field hg α i f).symm).symm

end Layout

end Embed

end Exciton
