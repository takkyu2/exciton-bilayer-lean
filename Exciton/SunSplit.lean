module

public import Exciton.SunSlices

/-! Off-center and endpoint identities for the uncut winding sum. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


theorem add_head {F : ℕ → ℝ} (h : HasSum (fun k => F (k+1)) a) :
    HasSum F (F 0+a) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa only [sum_range_one,add_sub_cancel_left] using h

theorem split_kernel (hL : 2 ≤ L)
    (h₁ : HasSum (fun k : ℕ => c * gaussian (y+((k:ℝ)+1)*L)) a)
    (h₂ : HasSum (fun k : ℕ => c * gaussian (y-((k:ℝ)+1)*L)) b) :
    c * kernel L y = (c * gaussian y + a) + b := by
  let F (z : ℤ) := c * gaussian (y+z*L)
  have ht : HasSum (fun k : ℕ => F (k:ℤ)) (c * gaussian y+a) := by
    have he : HasSum (fun k : ℕ => F ((k+1:ℕ):ℤ)) a := by
      simpa only [F,Int.cast_natCast,Int.cast_add,Int.cast_one,Nat.cast_add,Nat.cast_one] using h₁
    simpa only [F,Nat.cast_zero,Int.cast_zero,zero_mul,add_zero] using
      add_head (F:=fun k : ℕ => F (k:ℤ)) he
  have hu : HasSum (fun k : ℕ => F (-((k:ℤ)+1))) b := by
    simpa only [F,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,
      neg_mul,sub_eq_add_neg] using h₂
  exact ((has_kernel hL y).mul_left c).unique
    (HasSum.of_nat_of_neg_add_one (f:=F) ht hu)

theorem Fine.period_two (q : Fine R h n d x) : 2 ≤ period R := by
  linarith only [q.long,q.large]

theorem Fine.middle (q : Fine R h n d x) (hm : m ∈ core n)
    (hy : -1 < y) (hy' : -1 < period R-y) :
    coeff R h n m * kernel (period R) (y-m*h) =
      (coeff R h n m * gaussian (y-m*h) +
        bare R h n y * series (part R h n (n-m)) y) +
      bare R h n y * series (part R h n m) (period R-y) := by
  obtain ⟨hm₀,hm₁⟩ := core_iff.mp hm
  apply split_kernel q.period_two
  · have ht := q.left_sum (show 0 < n-m by omega) (Nat.sub_le n m) hy
    have he (k : ℕ) : y+tailArg R h (n-m) k = y-m*h + (k+1)*period R := by
      rw [tailArg,Nat.cast_sub hm₁.le,sub_mul,q.length]
      ring
    simpa only [he,q.coeff_flip hm₁.le] using ht
  have ht := q.left_sum hm₀ hm₁.le hy'
  have he (k : ℕ) : period R-y+tailArg R h m k = -(y-m*h-((k:ℝ)+1)*period R) := by
    unfold tailArg
    ring
  simpa only [he,gaussian_even,q.bare_flip] using ht

theorem Fine.endpoint (q : Fine R h n d x) (hy : -1 < y) (hy' : -1 < period R-y) :
    kernel (period R) y = (gaussian y + bare R h n y * series (part R h n n) y) +
      (gaussian (y-period R)+bare R h n y * series (part R h n n) (period R-y)) := by
  have ht := q.left_sum q.num le_rfl hy
  have hu := q.left_sum q.num le_rfl hy'
  have he (k : ℕ) : tailArg R h n k = ((k:ℝ)+1)*period R := by
    rw [tailArg,q.length]; ring
  have hv : HasSum (fun k : ℕ => 1 * gaussian (y-(k+1)*period R))
      (gaussian (y-period R)+bare R h n y * series (part R h n n) (period R-y)) := by
    let F (k : ℕ) := 1 * gaussian (y-((k:ℝ)+1)*period R)
    have hp : HasSum (fun k => F (k+1)) (bare R h n y * series (part R h n n) (period R-y)) := by
      have hq (k : ℕ) : period R-y+tailArg R h n k =
          -(y-(((k:ℝ)+1)+1)*period R) := by rw [he]; ring
      simpa only [hq,gaussian_even,q.bare_flip,q.coeff_top,F,Nat.cast_add,Nat.cast_one] using hu
    simpa only [F,Nat.cast_zero,zero_add,one_mul] using add_head (F:=F) hp
  simpa only [one_mul] using split_kernel q.period_two
    (a:=bare R h n y * series (part R h n n) y)
    (by simpa only [q.coeff_top,he] using ht) hv

end Exciton.Solis
