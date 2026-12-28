module

public import Exciton.VortStage

/-! A real compact primitive of a point charge minus the same terminal distribution for all sources. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {a k : ι} {q : Faces N} {b b' : ι → Point N → ℝ} {w : ℕ}


theorem source_curl (h : Twin i j) (o y x : Point N) (n : ℕ) :
    rcurl (source i j o y n) x i j =
    (if x=y then 1 else 0) - profile i j o (width (n+1)) x := by
  rw [source,rcurl_sum]
  let F (t : ℕ) := profile i j (pivot o y n t) (width t) x
  have ht : (∑ t ∈ range (n+1), rcurl (stage i j o y n t) x i j) =
      ∑ t ∈ range (n+1), (F t - F (t+1)) :=
    sum_congr rfl fun t ht => stage_curl h o y x (Nat.le_of_lt_succ (mem_range.mp ht))
  rw [ht,sum_range_sub' F]
  simp only [F,pivot,Nat.zero_le,ite_true,not_le.mpr (Nat.lt_succ_self n),ite_false,
    show width 0 = 0 by rfl,h.point]

theorem source_cost (h : Twin i j) (hd : Fintype.card ι = 2) (hf : fits N (2^n))
    (hy : distance o y ≤ 2^n) : cost (source i j o y n) univ ≤ ((n:ℝ)+1)^2*5000 := by
  have hh := cost_sum_le (range (n+1)) (stage i j o y n) (fun t ht =>
    stage_cost h hd hf hy (Nat.le_of_lt_succ (mem_range.mp ht)))
  simpa only [card_range,Nat.cast_add,Nat.cast_one,source] using hh

theorem source_box (h : Twin i j) (hd : Fintype.card ι = 2)
    (hy : distance o y ≤ 2^n) (k : ι) : boxed o (10*2^n) (source i j o y n k) :=
  boxed_sum _ _ (fun _ ht => stage_box h hd hy (Nat.le_of_lt_succ (mem_range.mp ht))) k

def sheet (i j : ι) (o : Point N) (n : ℕ) (X : Finset (Point N)) (q : Faces N) : Edges N :=
  ∑ y ∈ X, (q y i j:ℝ) • source i j o y n

theorem sheet_curl (h : Twin i j) (hn : neutral q) (hs : onSites q X)
    (o x : Point N) (n : ℕ) : rcurl (sheet i j o n X q) x i j = (q x i j : ℝ) := by
  have ht : ∑ y ∈ X, (q y i j:ℝ) = 0 := by
    rw [← h.total hn]
    exact sum_subset (subset_univ X) fun y _ hy => by simp [hs y hy]
  rw [sheet,rcurl_sum]
  simp only [rcurl_smul,source_curl h,mul_sub,sum_sub_distrib,← sum_mul,ht,zero_mul,sub_zero,
    mul_ite,mul_one,mul_zero]
  by_cases hx : x ∈ X
  · simp [hx]
  simp [hx,hs x hx]

end Exciton.Boreas.Vortex
