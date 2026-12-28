module

public import Exciton.VortSource

/-! The planar primitive has squared norm at most a constant times the squared number of doubling steps. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {a k : ι} {q : Faces N} {b b' : ι → Point N → ℝ} {w : ℕ}


theorem face_sq (q : Faces N) (X : Finset (Point N)) (i j : ι) :
    (∑ x ∈ X, (q x i j:ℝ)^2) ≤ (mag q:ℝ) := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun _ _ _ => sq_nonneg _)).trans ?_
  have hk : (∑ x, (q x i j).natAbs^2) ≤ mag q := by
    apply sum_le_sum
    intro x _
    exact (single_le_sum (f:=fun k => (q x i k).natAbs^2)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (single_le_sum (f:=fun a => ∑ k, (q x a k).natAbs^2) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have he := Nat.cast_le (α:=ℝ) |>.mpr hk
  simpa [Nat.cast_sum] using he

theorem sheet_box (h : Twin i j) (hd : Fintype.card ι = 2) (hs : X ⊆ ball o (2^n))
    (q : Faces N) (k : ι) : boxed o (10*2^n) (sheet i j o n X q k) := by
  unfold sheet
  apply boxed_sum
  intro y hy a x t hx
  rw [Pi.smul_apply,Pi.smul_apply,source_box h hd (mem_ball.mp (hs hy)) a x t hx,smul_zero]

theorem sheet_cost (h : Twin i j) (hd : Fintype.card ι = 2) (hf : fits N (2^n))
    (hs : X ⊆ ball o (2^n)) (hm : X.card ≤ m) (hq : mag q ≤ m) :
    cost (sheet i j o n X q) univ ≤ (m:ℝ)^2*((n:ℝ)+1)^2*5000 := by
  unfold sheet
  refine (cost_sum X _).trans ?_
  have ht : (∑ y ∈ X, (q y i j:ℝ)^2) ≤ m := (face_sq q X i j).trans (by exact_mod_cast hq)
  have ha : (X.card:ℝ) ≤ m := by exact_mod_cast hm
  rw [show (m:ℝ)^2*((n:ℝ)+1)^2*5000 = m * (m * (((n:ℝ)+1)^2*5000)) by ring]
  refine mul_le_mul ha ?_ (sum_nonneg fun _ _ => cost_nn ..) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ((n:ℝ)+1)^2*5000))
  rw [sum_mul]
  exact sum_le_sum fun y hy => by
    rw [cost_smul]
    exact mul_le_mul_of_nonneg_left (source_cost h hd hf (mem_ball.mp (hs hy))) (sq_nonneg _)

theorem two_local (hd : Fintype.card ι = 2) (hf : fits N (2^n)) (hs : X ⊆ ball o (2^n))
    (hm : X.card ≤ m) (hq : mag q ≤ m) (hp : onSites q X) (hc : Cycle q) (hn : neutral q) :
    ∃ b : Edges N, realizes b q univ ∧ (∀ k, boxed o (10*2^n) (b k)) ∧
      cost b univ ≤ (m:ℝ)^2*((n:ℝ)+1)^2*5000 := by
  obtain ⟨i,j,h⟩ := twins hd
  exact ⟨_,h.realizes hc (fun x => sheet_curl h hn hp o x n),sheet_box h hd hs q,
    sheet_cost h hd hf hs hm hq⟩

end Exciton.Boreas.Vortex
