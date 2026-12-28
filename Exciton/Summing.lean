module

public import Exciton.CellCuts

/-! Summing the cell metric decay with a constant independent of all side lengths. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Torus

theorem quarter_sum {J : Type} [Fintype J] {f : J → ℕ} (hf : Function.Injective f) :
    (∑ x, (1/4:ℝ)^f x) ≤ 2 := by
  classical
  let s := univ.image f
  let n := s.sup id + 1
  have hn : s ⊆ range n := fun i hi => mem_range.mpr
    (Nat.lt_succ_of_le (show i ≤ s.sup id from le_sup (f := id) hi))
  rw [← sum_image (f := fun j => (1/4:ℝ)^j) hf.injOn]
  apply (sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => by positivity)).trans
  linarith [geom_sum_mul (1/4:ℝ) n,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) n]

theorem ring_sum {n : ℕ} [NeZero n] (x : ZMod n) :
    (∑ y, (1/4:ℝ)^Plane.rad (y-x)) ≤ 4 := by
  let g := fun t : ZMod n => n - t.val
  have hg : Function.Injective g := by
    intro u v h
    apply ZMod.val_injective
    have := u.val_lt
    have := v.val_lt
    unfold g at h
    omega
  apply ((Equiv.subRight x).sum_comp (fun u => (1/4:ℝ)^Plane.rad u)).trans_le
  calc
    _ ≤ ∑ y : ZMod n, ((1/4:ℝ)^y.val + (1/4:ℝ)^g y) := by
      apply sum_le_sum
      intro y _
      unfold Plane.rad g
      rcases le_total y.val (n-y.val) with h|h
      · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
      rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    _ ≤ 4 := by rw [sum_add_distrib]; linarith [quarter_sum hg,quarter_sum (ZMod.val_injective n)]

variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]

theorem sum_metric (hi : Fintype.card ι ≤ 3) (x : Point N) :
    (∑ y : Point N, (1/4:ℝ)^distance x y) ≤ 64 := by
  let f (i : ι) (z : ZMod (N i)) := (1/4:ℝ)^Plane.rad (z-x i)
  have he : ∏ i, ∑ z, f i z = ∑ y : Point N, (1/4:ℝ)^distance x y := by
    simp only [Fintype.prod_sum f,f,prod_pow_eq_pow_sum,distance]
  rw [← he]
  calc
    _ ≤ ∏ _ : ι, (4:ℝ) := by
      gcongr with i
      exact ring_sum _
    _ ≤ 4^3 := by rw [prod_const,card_univ]; gcongr; norm_num
    _ = 64 := by norm_num

end Exciton.Cold
