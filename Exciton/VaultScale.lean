module

public import Exciton.CrestCost

/-! One scale for the local and uniform parts in dimensions up to three. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

namespace Trails
open Spread Knots
variable {i j o : Point N} {n k : ℕ} {e f : Edge N}
    {p : (Edge N → ℝ) → ℝ} {z u v : ℝ}

variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η M : ℝ} {A : Edge N → ℝ}

omit [DecidableEq ι] in
theorem dim_cost (hd : Fintype.card ι ≤ 3) : volume ι ≤ 343 :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7) hd).trans (by norm_num)

omit [DecidableEq ι] in
theorem lump (hd : Fintype.card ι ≤ 3) (hc : 0 ≤ c) (hs : c ≤ 1) :
    16*(pull ι (640*c))^2 ≤ 10^27*c := by
  have ha := pow_le_pow_left₀ (volume_nn ι) (dim_cost hd) 2
  have hh : pull ι (640*c) ≤ 16640*(640*c)*343^2 :=
    mul_le_mul_of_nonneg_left ha (by positivity)
  have ht := pow_le_pow_left₀ (show 0 ≤ pull ι (640*c) by unfold pull; positivity) hh 2
  nlinarith [mul_le_of_le_one_right hc hs]

theorem scale (hd : Fintype.card ι ≤ 3) (hc : 0 ≤ c) (hs : c ≤ 1) (e f : Edge N) :
    toll (81920*c) e f + 16*(pull ι (640*c))^2 / Fintype.card (Point N) ≤
    10^27*c*((3/4:ℝ)^distance e.1 f.1 + 1/Fintype.card (Point N)) := by
  rw [mul_add,mul_one_div]
  refine add_le_add ?_
    (div_le_div_of_nonneg_right (lump hd hc hs) (Nat.cast_nonneg _))
  refine mul_le_mul_of_nonneg_right ?_ (fall_nn _ _)
  have ht := pow_le_pow_left₀ (volume_nn ι) (dim_cost hd) 3
  exact (mul_le_mul_of_nonneg_left ht (show 0 ≤ 16*(81920*c) by positivity)).trans
    (by linarith)

end Trails

end Torus

end Exciton
