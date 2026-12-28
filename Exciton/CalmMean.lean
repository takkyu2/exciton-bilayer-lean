module

public import Exciton.Circle

/-! Linear positive averages of real angular observables. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

section
variable {f g : (Point N → ℝ) → ℝ}

theorem angular_add (L : ℕ) (W f g : (Point N → ℝ) → ℝ) :
    angularMean L W (fun x => f x + g x) = angularMean L W f + angularMean L W g := by
  simp only [angularMean,mul_add,sum_add_distrib,add_div]

theorem angular_sub (L : ℕ) (W f g : (Point N → ℝ) → ℝ) :
    angularMean L W (fun x => f x - g x) = angularMean L W f - angularMean L W g := by
  simp only [angularMean,mul_sub,sum_sub_distrib,sub_div]

theorem angular_mul (L : ℕ) (W : (Point N → ℝ) → ℝ) (a : ℝ)
    (f : (Point N → ℝ) → ℝ) :
    angularMean L W (fun x => a * f x) = a * angularMean L W f := by
  simp only [angularMean,mul_left_comm _ a,← mul_sum,mul_div_assoc]

theorem angular_sum {I : Type} [Fintype I] (L : ℕ) (W : (Point N → ℝ) → ℝ)
    (a : I → (Point N → ℝ) → ℝ) :
    angularMean L W (fun x => ∑ i, a i x) = ∑ i, angularMean L W (a i) := by
  simp only [angularMean,mul_sum,← sum_div]
  rw [sum_comm]

theorem angular_le (L : ℕ) (hw : ∀ θ, 0 < W θ) (h : ∀ x, f x ≤ g x) :
    angularMean L W f ≤ angularMean L W g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (h _) (hw _).le) (sum_nonneg fun _ _ => (hw _).le)

theorem angular_const (L : ℕ) [NeZero L] (hw : ∀ θ, 0 < W θ) (a : ℝ) :
    angularMean L W (fun _ => a) = a := by
  have hp : 0 < ∑ i, W (gridAngle L i) := sum_pos (fun _ _ => hw _) univ_nonempty
  rw [angularMean,← sum_mul,mul_div_cancel_left₀ _ hp.ne']

end

def defectAngle (o u : Point N) (θ : Point N → ℝ) := 1 - Real.cos (θ o - θ u)

theorem bond_averaged (L : ℕ) [NeZero L] (hw : ∀ θ, 0 < W θ) (o u : Point N) :
    angularMean L W (defectAngle o u) = 1 - bulkPhase L W o u := by
  unfold defectAngle bulkPhase
  rw [angular_sub,angular_const _ hw]

theorem bond_nonneg (L : ℕ) [NeZero L] (hw : ∀ θ, 0 < W θ) (o u : Point N) :
    0 ≤ 1 - bulkPhase L W o u := by
  rw [← bond_averaged _ hw,← angular_const L hw 0]
  exact angular_le _ hw fun _ => sub_nonneg.mpr (Real.cos_le_one _)

end Torus

end Exciton
