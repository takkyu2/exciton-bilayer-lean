module

public import Exciton.ShoalPath

/-! Sum the effect of one edge along all shortest paths from one marked endpoint. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

namespace Trails
open Spread Knots
variable {ε : ℝ} {W : (Point N → ℝ) → ℝ} {i : Point N} {k : ℕ}


variable {A B : Edge N → ℝ} {t u : Point N → ℝ} {j : Point N} {E : Type}
    {G : (Point N → ℝ) → E}

open Filter Topology

theorem rooted_continuous (i : Point N) : Continuous (rooted i) := by
  apply continuous_pi
  intro j
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun B : Edge N → ℝ => ∑ e, |B e-A e|) := by fun_prop
  have ht := hc.tendsto A
  simp only [sub_self,abs_zero,sum_const_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun B => ?_) ht
  rw [Real.dist_eq]
  have he (D : Edge N → ℝ) (e : Edge N) (v : ℝ) :
      |read i j (D + Pi.single e v) - read i j D| ≤ |v| := by
    rw [(read_integral i j).add,add_sub_cancel_left]
    rcases (read_integral i j).step e v with h|⟨_,_,_,h|h⟩ <;> simp [h]
  simpa only [show A+(B-A) = B by abel,rooted,Pi.sub_apply] using
    from_one (g:=read i j) (u:=B-A) (c:=fun e => |(B-A) e|) (fun D e => he D e _) A

theorem rooted_point (i j : Point N) (e : Edge N) (u : ℝ) :
    (1/2:ℝ)^distance i j * |rooted i (Pi.single e u) j| ≤ fall i j * fall i e.1 * |u| := by
  unfold rooted
  rcases (read_integral i j).step e u with h|⟨ha,_,_,h⟩
  · rw [h,abs_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (fall_nn _ _) (fall_nn _ _)) (abs_nonneg _)
  have hh : |read i j (Pi.single e u)| = |u| := by rcases h with h|h <;> simp [h]
  rw [hh]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) ha) (fall_nn i j))
  unfold fall
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem rooted_sum (i : Point N) (e : Edge N) (u : ℝ) :
    ∑ j, (1/2:ℝ)^distance i j * |rooted i (Pi.single e u) j| ≤
      volume ι * fall i e.1 * |u| := by
  refine (sum_le_sum (s:=univ) fun j _ => rooted_point i j e u).trans ?_
  rw [← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (geometric i)
    (fall_nn ..)) (abs_nonneg _)

end Trails

end Torus


end Exciton
