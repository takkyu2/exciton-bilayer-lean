module

public import Exciton.MeltControl

/-! Polynomial bounds for the number of sites and the microscopic current on a fixed cell. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]


open Weak
variable {S : ι → ℕ} [∀ i, NeZero (S i)] {m n : ℕ} {β U b C ξ : ℝ} {w : Edge S → ℝ}
    {ρ : ι → ℝ} {K : ι → ℝ}

theorem sites_upper (h : Fintype.card (Point P) ≤ Fintype.card (Point N)) :
    (Fintype.card (Box P N):ℝ) ≤ (Fintype.card (Point N):ℝ)^2 := by
  have he : Fintype.card (Box P N) = Fintype.card (Point P)*Fintype.card (Point N) := by
    rw [card_box,card_point,card_point]
  rw [he,sq,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem graph_extent (w : Bond P N → ℝ) (hd : Fintype.card ι ≤ 3)
    (hb : 0 ≤ b) (hV : (Fintype.card (Box P N):ℝ) ≤ (Fintype.card (Point N):ℝ)^2)
    (hs : 1+36*|β| * b ≤ Fintype.card (Point N)) :
    extensive (grid w) β b ≤ (Fintype.card (Point N):ℝ)^3 := by
  let M : ℝ := Fintype.card (Point N)
  have hm : 1 ≤ M := by unfold M; exact_mod_cast Nat.succ_le_iff.mpr (Fintype.card_pos (α:=Point N))
  have hd' : (Fintype.card (Edge (fun i => P i*N i)):ℝ) ≤ M^2*3 := by
    rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul hV (by exact_mod_cast hd) (Nat.cast_nonneg _) (sq_nonneg _)
  have hp := mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ 12*|β| * b)
  unfold extensive
  change 1+_ ≤ M^3
  have hs' : 1+36*|β| * b ≤ M := hs
  linarith only [mul_le_mul_of_nonneg_left hs' (sq_nonneg M),hp,one_le_pow₀ (n:=2) hm]

end Torus


end Exciton
