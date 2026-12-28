module

public import Exciton.BorealHodge
public import Exciton.BorealPart

/-! Fixed-scale contraction of local square mass. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}


theorem Calm.interior (q : Calm A S p) (hb : ball o r ⊆ S) (hc : Coeff A)
    (i : ι) (hr : 0 < r) (hr' : r ≤ N i) (hh : 2*h ≤ r) :
    (r:ℝ)*localSq o h p ≤ 1200000012 * (2*h+1:ℝ) * localSq o r p := by
  rw [local_cols,local_cols,mul_sum,mul_sum]
  exact sum_le_sum fun k _ => (q.harm hb k).interior hc i hr hr' hh

def jump : ℕ := 1000000000000000

theorem Calm.small (q : Calm A S p) (hb : ball o r ⊆ S) (hc : Coeff A)
    (i : ι) (hr' : r ≤ N i) (hh : jump*h ≤ r) (hp : 0 < h) :
    1024 * localSq o h p ≤ localSq o r p := by
  unfold jump at hh
  have hr : 0 < r := by omega
  have hx := q.interior hb hc i hr hr' (show 2*h ≤ r by omega)
  have he : 1024 * (1200000012 * (2*(h:ℝ)+1)) ≤ r := by
    exact_mod_cast (show 1024 * (1200000012 * (2*h+1)) ≤ r by omega)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
  linarith only [hx,mul_le_mul_of_nonneg_right he
    (show 0 ≤ localSq o r p from part_nn ..)]

end Exciton.Boreas
