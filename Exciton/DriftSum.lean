module

public import Exciton.DriftFine

/-! Sum the finitely many source layers and absorb uniform relative errors in the angular density. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex.Drift
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open MeasureTheory Filter Topology Real
variable {W U : (Point N → ℝ) → ℝ} {θ : Point N → ℝ} {K ρ : ι → ℝ} {P : ι → ℕ}


variable {c ε : ℝ} {I : Type} [Fintype I] {H : I → (Point N → ℝ) → ℝ}

theorem fine_sum (hf : ∀ j, ∀ᶠ m : ℕ in atTop, Fine y m (H j) (1+1/400)) :
    ∀ᶠ m : ℕ in atTop, Fine y m (fun θ => ∑ j, H j θ) (1+1/400) := by
  filter_upwards [eventually_all.mpr hf] with m hm
  unfold Fine
  simp only [mul_sum]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun f j =>
    (1+1/400:ℝ)*H j (gridAngle m f))]
  apply sum_le_sum
  intro j _
  rw [← mul_sum]
  exact hm j

theorem Fine.scale (h : Fine y m U ε) (hc : 0 ≤ c) :
    Fine y m (fun θ => c * U θ) ε := by
  unfold Fine
  calc
    _ = c * ∑ f, lossFactor y (gridAngle m f) * U (gridAngle m f) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..
    _ ≤ _ := by rw [← mul_sum,mul_left_comm ε]; exact mul_le_mul_of_nonneg_left h hc

theorem Fine.close (h : Fine y m U (1+1/400)) (hu : ∀ θ, 0 ≤ U θ)
    (he : ε ≤ 1/10000) (hh : ∀ θ, |W θ - U θ| ≤ ε * U θ) :
    Fine y m W (1+1/200) := by
  have ht (θ) := abs_le.mp ((hh θ).trans (mul_le_mul_of_nonneg_right he (hu θ)))
  have hp (θ) : W θ ≤ (1+1/10000)*U θ := by linarith only [(ht θ).2]
  have hm (θ) : (1-1/10000)*U θ ≤ W θ := by linarith only [(ht θ).1]
  unfold Fine
  calc
    _ ≤ (1+1/10000) * (∑ f, lossFactor y (gridAngle m f) * U (gridAngle m f)) := by
      rw [mul_sum]
      refine sum_le_sum fun f _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hp _) (zero_le_one.trans (loss_range ..).1)
    _ ≤ (1+1/10000) * ((1+1/400) * ∑ f, U (gridAngle m f)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ (1+1/200) * ((1-1/10000)*∑ f, U (gridAngle m f)) := by
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg fun _ _ => hu _)
    _ ≤ _ := by
      rw [mul_sum (a:=(1-1/10000:ℝ))]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => hm _) (by norm_num)

end Exciton.Boreas.Vortex.Drift
