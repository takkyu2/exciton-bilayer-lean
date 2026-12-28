module

public import Exciton.CrossTurns
public import Exciton.TurnCost
public import Exciton.TwinDisk

/-! A simultaneous analytic family on all hopping and exchange corners. -/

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

open Expansion

def cubeGen (J : Finset ι) (β t : ℝ) (W M : Mat (Fock Z)) (z : ι → ℂ) :=
  D.blend G V J β t + W + (∑ i ∈ J, z i • D.residue h β t i) +
    actBy (D.rotorSum h J t z) M

include h

theorem rotor_diff (J : Finset ι) (t : ℝ) : DiscDiff (D.rotorSum h J t) := by
  intro x i
  simp only [rotorSum,Pi.add_apply,Pi.smul_apply]
  exact Differentiable.fun_sum fun j _ => by fun_prop

theorem cube_diff (J : Finset ι) (β t : ℝ) (W M : Mat (Fock Z)) :
    DiscDiff (D.cubeGen h J β t W M) := by
  intro x i
  have hd := D.rotor_diff h J t x i
  refine Differentiable.add (Differentiable.add (differentiable_const _) ?_)
    (((diff_exp.comp hd).mul_const M).mul (diff_exp.comp hd.neg))
  simp only [Pi.add_apply,Pi.smul_apply]
  exact Differentiable.fun_sum fun j _ => by fun_prop

omit h [Fintype ι] [Fintype Z] [DecidableEq Z] in
theorem mask_select (hi : I ⊆ J) (V : ι → Mat (Fock Z)) :
    ∑ i ∈ J, mask I i • V i = ∑ i ∈ I, V i := by
  rw [← sum_subset hi (f:=fun i => mask I i • V i) (fun i _ h => by simp [mask,h])]
  exact sum_congr rfl fun i hi => by simp [mask,hi]

theorem cube_mask (hp : Packed G.near J) (hd : Disjoint B J)
    (hi : I ⊆ J) (β t : ℝ) (W : Mat (Fock Z)) :
    D.cubeGen (D.muted_parts h B) J β t W (D.gain G V (β*t^2) B) (mask I) =
      actBy (D.rotorSum (D.muted_parts h B) J t (mask I))
        (D.blend G V (B ∪ (J \ I)) β t) + W := by
  have hh : Disjoint B (J \ I) := Disjoint.mono_right sdiff_subset hd
  rw [cubeGen,rotorSum,mask_select hi,mask_select hi,blend_union _ _ _ hh,act_add,
    D.turns_corner (D.muted_parts h B) hp hi]
  abel

theorem cube_heat (hp : Packed G.near J) (hd : Disjoint B J)
    (hi : I ⊆ J) (β t : ℝ) (hw : W * sectionAt Z m m = 0)
    (hv : ∀ i, Commute (V i) (numberBlock Z m)) (s : ℝ) :
    actBy (-(D.rotorSum (D.muted_parts h B) J t (mask I)))
      (exp (s • D.cubeGen (D.muted_parts h B) J β t W (D.gain G V (β*t^2) B) (mask I))) *
        sectionAt Z m m = exp (s • D.blend G V (B ∪ (J \ I)) β t) * sectionAt Z m m := by
  have hc : Commute (D.rotorSum (D.muted_parts h B) J t (mask I)) (sectionAt Z m m) := by
    rw [D.rotor_mute h hd,section_equal]
    exact Commute.sum_left _ _ _ fun i _ =>
      (((h.well i).pivot_commutes (D.keep_pair G m i) (hv i)).smul_left _).smul_left _
  rw [act_exp,act_real,D.cube_mask h hp hd hi,act_add,act_back]
  apply project_heat (D.blend_keep G hv _ β t)
  rw [actBy,Matrix.mul_assoc,neg_neg,hc.exp_left.eq,← Matrix.mul_assoc,Matrix.mul_assoc _ W _,
    hw,Matrix.mul_zero,Matrix.zero_mul]

end Layout

end Embed

end Exciton
