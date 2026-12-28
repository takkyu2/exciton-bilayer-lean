module

public import Exciton.BorealTrace

/-! Controlling a ball by a transverse band and removing the cutoff. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}


theorem band_le (o : Point N) (h : ℕ) (v : Point N → ℝ) (i : ι) :
    mass o h v ≤ ∑ z ∈ Plane.band (N i) h, slice v i (o i+z) := by
  unfold slice
  rw [sum_comm,mass,ball,sum_filter]
  apply sum_le_sum
  intro x _
  split
  · next hx =>
    have hz : x i - o i ∈ Plane.band (N i) h := by
      rw [Plane.band,mem_filter]
      exact ⟨mem_univ _,(single_le_sum (f:=fun j => Plane.rad (x j-o j))
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hx⟩
    refine le_trans ?_ (single_le_sum (fun z _ => ?_) hz)
    · rw [add_sub_cancel,ite_eq_left rfl]
    split <;> positivity
  apply sum_nonneg
  intro z _
  split <;> positivity

theorem inside (o : Point N) (u : Point N → ℝ) (hh : 2*h ≤ r) :
    ((r:ℝ)/2)^2 * mass o h u ≤ mass o h (localize o r u) := by
  rw [mass,mass,mul_sum]
  apply sum_le_sum
  intro x hx
  have hd := mem_ball.mp hx
  rw [localize,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by norm_num),tent]
  exact_mod_cast (show r ≤ (r-distance o x)*2 by omega)

theorem Harm.interior (q : Harm A o r u) (hc : Coeff A) (i : ι) (hr : 0 < r)
    (hr' : r ≤ N i) (hh : 2*h ≤ r) :
    (r:ℝ) * mass o h u ≤ 1200000012 * (2*h+1:ℝ) * mass o r u := by
  have he := (inside o u hh).trans ((band_le o h _ i).trans
    (sum_le_card_nsmul _ _ _ (fun z _ => q.slice hc i hr hr' (o i+z))))
  rw [nsmul_eq_mul] at he
  have hb : ((Plane.band (N i) h).card:ℝ) ≤ 2*h+1 := by exact_mod_cast Plane.band_card _ h
  have hn := mass_nn o r u
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hb (show 0 ≤ 300000003*(r:ℝ)*mass o r u
    by positivity)]

end Exciton.Boreas
