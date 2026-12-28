module

public import Exciton.VortThree

/-! An energy bound for a three-dimensional primitive polynomial in the initial mass. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {M : Type} [AddCommGroup M] {f g : Point N → M}
    {a : ι} {c : ZMod (N i)} {q : Faces N} {u : Lines N}


def castLines (u : Lines N) (i : ι) (x : Point N) : ℝ := (u i x : ℝ)

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem cast_curl (u : Lines N) (x : Point N) (i j : ι) :
    rcurl (castLines u) x i j = (curl u x i j : ℝ) := by
  simp [rcurl,castLines,fd,curl]

theorem cast_exact (h : curl u = q) : realizes (castLines u) q univ := by
  intro x _ i j
  rw [cast_curl,h]

theorem cost_support {b : ι → Point N → ℝ} {R : ℝ}
    (hd : Fintype.card ι ≤ 3) (hs : ∀ i x, x ∉ X → b i x = 0)
    (hb : ∀ i x, |b i x| ≤ R) : cost b univ ≤ X.card * (3*R^2) := by
  have he : cost b X = cost b univ := by
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    simp [strength,fun i => hs i x hx]
  rw [← he]
  have hx (x) : strength b x ≤ 3 * R^2 := by
    have hh := sum_le_sum (s:=univ) fun i _ =>
      (show b i x ^ 2 ≤ R^2 by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb i x) 2)
    rw [sum_const,card_univ,nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _))
  exact (sum_le_sum (s:=X) fun x _ => hx x).trans (by simp)

theorem collar_card (X : Finset (Point N)) (r : ℕ) (hd : Fintype.card ι ≤ 3) :
    (collar X (r+1)).card ≤ X.card * (2*r+1)^3 := by
  unfold collar
  rw [Nat.add_sub_cancel]
  exact card_biUnion_le.trans ((sum_le_sum fun x _ => volume x r hd).trans (by simp))

theorem Localized.cost_le (h : Localized X q m u) (hd : Fintype.card ι ≤ 3)
    (hm : X.card ≤ m) (ht : mag q ≤ m) :
    cost (castLines u) univ ≤ 10000*((m:ℝ)+1)^6 := by
  have hc : (collar X (6*m+4)).card ≤ m*(12*(m+1))^3 := by
    have hb := collar_card X (6*m+3) hd
    exact hb.trans (Nat.mul_le_mul hm (Nat.pow_le_pow_left (by omega) _))
  have hb (i x) : |castLines u i x| ≤ (m:ℝ) := by
    unfold castLines
    exact_mod_cast (h.bound i x).trans (Int.ofNat_le.mpr ht)
  have hs (k x) (he : x ∉ collar X (6*m+4)) : castLines u k x = 0 := by
    rw [castLines,h.holds k x he,Int.cast_zero]
  refine (cost_support hd hs hb).trans ?_
  have hk : ((collar X (6*m+4)).card:ℝ) ≤ m*(12*((m:ℝ)+1))^3 := by exact_mod_cast hc
  calc
    _ ≤ ((m:ℝ)+1)*(12*((m:ℝ)+1))^3 * (3*((m:ℝ)+1)^2) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact hk.trans (by gcongr; linarith)
      gcongr; linarith
    _ = 5184*((m:ℝ)+1)^6 := by ring
    _ ≤ _ := by gcongr; norm_num

end Exciton.Boreas.Vortex
