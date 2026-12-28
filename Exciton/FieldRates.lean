module

public import Exciton.SingleTail

/-! Interpolation to the physical chemical Orbital.potential. Exact singleton and dimer costs along the whole path. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {v : Mode X} {u : Tilt}
    {β U μ t h : ℝ} {K : Op (Mode X)}


def swing (d : Pairing X) (U μ : ℝ) : Tilt :=
  fun b => Orbital.potential d * (U/64-1) + if b then -(U/2+μ) else U/2+μ

def fieldRate (d : Pairing X) (u : Tilt) (v : Mode X) : ℝ :=
  (cost d v.1:ℝ) - (if d.high v.1 then u v.2 else -u v.2)

theorem base_tune (d : Pairing X) (u : Tilt) (v : Mode X) :
    Tuned (base d 1 (atReal u)) (bit v true) (fieldRate d u v) := by
  have ht := base_defect d 1 (atReal u) v
  have hr : rate d 1 (atReal u) v = (fieldRate d u v : ℂ) := by
    simp only [rate,ch,inv_one,one_smul,fieldRate]
    split <;> simp [couple_tag,couple_neg,atReal]
  rw [defect,hr,Complex.coe_smul,add_comm,← eq_neg_iff_add_eq_zero,neg_sub] at ht
  exact ht.symm

omit [Fintype X] in
theorem single_rates (hx : d.mate x = x) (hu : U ≤ scale) (hp : 0 < U)
    (hm : |μ| ≤ 3*U/8) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let a := fieldRate d (t • swing d U μ) (firstMode d x)
    let b := fieldRate d (t • swing d U μ) (nextMode d x)
    U/32 ≤ a+U ∧ U/32 ≤ b ∧ U/32 ≤ a+b := by
  have hh := d.fixed x hx
  have h₀ := mul_le_mul_of_nonneg_left (abs_le.mp hm).1 ht.1
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hm).2 ht.1
  have h₂ : 0 ≤ (1-t)*(1-U) :=
    mul_nonneg (sub_nonneg.mpr ht.2) (by unfold scale at hu; linarith)
  have h₃ := mul_le_mul_of_nonneg_right ht.2 hp.le
  cases hd : d.dilute <;>
    norm_num [fieldRate,cost,firstMode,nextMode,hx,hh,hd,swing,Orbital.potential] <;>
    refine ⟨?_,?_,?_⟩ <;> linarith [ht.2]

omit [Fintype X] in
theorem dimer_rate (hx : d.mate v.1 ≠ v.1) (hu : U ≤ scale) (hp : 0 < U)
    (hm : |μ| ≤ 3*U/8) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ fieldRate d (t • swing d U μ) v := by
  have h₀ := mul_le_mul_of_nonneg_left (abs_le.mp hm).1 ht.1
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hm).2 ht.1
  have h₂ : 0 ≤ t*(1-U) := mul_nonneg ht.1 (by unfold scale at hu; linarith)
  have h₃ := mul_nonneg ht.1 hp.le
  cases hd : d.dilute <;> cases hv : d.high v.1 <;> cases hb : v.2 <;>
    norm_num [fieldRate,cost,hx,hd,hv,hb,swing,Orbital.potential] <;> linarith [ht.2]

end Exciton.Cold
