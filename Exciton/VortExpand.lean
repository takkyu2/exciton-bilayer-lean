module

public import Exciton.VortBare

/-! The same periodic correction applies to every lift of a given angular configuration. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Solis
variable {D R Λ : ℝ} {A : ι → ℝ}

variable {Q : ι → Arc} {B : ℕ} {α : ℝ} {φ : Wind N → ℝ} {p : Wind N}

open Glaze
variable {y₀ : Point N → ι → ℝ} {u : Lines N × Coloring N (Tones Q)}

variable {W : (Point N → ι → ℝ) → ℝ} {c : ι → ℝ}

def arcFee (Q : ι → Arc) (y : Point N → ι → ℝ) :=
  ∑ x, ∑ i, correction (Q i).scale (Q i).step (Q i).size (y x i)

def arcCost (Q : ι → Arc) (y : Point N → ι → ℝ) :=
  ∑ x, ∑ i, Solis.cost (Q i).scale (y x i)

def repeats (Q : ι → Arc) (W : (Point N → ι → ℝ) → ℝ) :=
  ∀ y z, W (translateField Q y z) = W y

def liftedFee (Q : ι → Arc) (W : (Point N → ι → ℝ) → ℝ) (w : Wind N) :=
  arcFee Q (physical w) + W (physical w)

def angleFactor (Q : ι → Arc) (W : (Point N → ι → ℝ) → ℝ) (y : Point N → ι → ℝ) :=
  exp (-(arcCost Q y)-W y)

theorem fee_repeats (Q : ι → Arc) : repeats Q (arcFee (N:=N) Q) := by
  intro y z
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  simpa only [translateField,zsmul_eq_mul] using
    ((Q i).data.mesh.periodic.zsmul (z i x)) (y x i)

theorem cost_exact (Q : ι → Arc) (y : Point N → ι → ℝ) :
    exp (-arcCost Q y) = exp (-arcFee Q y) * gaussianField Q y := by
  simp only [arcCost,arcFee,gaussianField,← sum_neg_distrib,Real.exp_sum,← prod_mul_distrib]
  exact prod_congr rfl fun x _ => prod_congr rfl fun i _ => (Q i).data.fine.exact _

theorem Tuning.expand (h : Tuning Q A D R Λ) (hr : repeats Q W) (y : Point N → ι → ℝ) :
    HasSum (fun u : Lines N × Coloring N (Tones Q) => h.ink.factor u.2 *
      shell (liftedFee Q W) (lift A Λ (castLines u.1) (fun x => h.ink.write (u.2 x)) + overlay y))
      (angleFactor Q W y) := by
  have he := (sortChoices N Q).hasSum_iff.mpr (has_field Q y)
  rw [angleFactor,show -(arcCost Q y) - W y = -(arcCost Q y) + -W y by ring,
    exp_add,cost_exact,mul_right_comm,← exp_add,← neg_add]
  refine (he.mul_left _).congr_fun fun u => ?_
  rw [h.entry,shell,sub_eq_add_neg,exp_add,liftedFee,physical_entry,fee_repeats Q,hr,
    Function.comp_apply,h.gaussians]
  ring

end Exciton.Boreas.Vortex
