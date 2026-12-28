module

public import Exciton.Casimir

/-! A pointwise nonnegative ground state correlation and the exact extensive staggered sum. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}

theorem signed_sum (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m < L.card) :
    ∑ x, ∑ y, (color L x * color L y) * groundG g (m+1) U x y =
      ((m:ℂ)+1-Lᶜ.card)*(L.card-(m:ℂ)) := by
  let _ := fixed_nonempty (show m+1 ≤ Fintype.card X from hr.trans_le (card_le_univ _))
  have ht := ground_scalar (H_hermitian g (m+1) U 0 0) _ (casimir h hs hl hr)
  simp only [up,raise,conjTranspose_sum,conjTranspose_smul,Complex.star_def,color_bar,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    pair_product,average_sum,average_smul,Finset.mul_sum,← mul_assoc] at ht
  rw [sum_comm] at ht
  refine Eq.trans ?_ ht
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [mul_comm (color L x)]
  rfl

open Filter Topology

theorem ground_sign (hg : Proper g) (hm : m ≤ Fintype.card X) (hu : 0 ≤ U)
    (x y : X) : 0 ≤ (groundG g m U x y).re := by
  have ht := (Complex.continuous_re.tendsto _).comp (G_limit g hm U x y)
  exact ge_of_tendsto ht ((eventually_ge_atTop (0:ℝ)).mono fun β hb =>
    (G_real hg hm hu hb 0 x y).2)

theorem ground_bounded (g : Net X E) (hm : m ≤ Fintype.card X) (U : ℝ)
    (x y : X) : ‖groundG g m U x y‖ ≤ 1 :=
  le_of_tendsto (G_limit g hm U x y).norm (Eventually.of_forall fun _ => G_le_one _ hm ..)

theorem absolute_sum (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) :
    ((m:ℝ)-Lᶜ.card)*(L.card+1-(m:ℝ)) ≤ ∑ x, ∑ y, (groundG g m U x y).re := by
  have hm := hr.trans (card_le_univ _)
  rcases hl.eq_or_lt with he|he
  · rw [show (m:ℝ)-Lᶜ.card = 0 by rw [he,sub_self],zero_mul]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ground_sign h.proper hm h.repels.le _ _
  cases m with
  | zero => omega
  | succ m =>
    have ht := congrArg Complex.re (signed_sum h hs (Nat.le_of_lt_succ he) hr)
    have he' : (((m:ℂ)+1-Lᶜ.card)*(L.card-(m:ℂ))).re =
        (((m+1:ℕ):ℝ)-Lᶜ.card)*(L.card+1-((m+1:ℕ):ℝ)) := by
      simp [Complex.mul_re]
    rw [he'] at ht
    simp only [Complex.re_sum] at ht
    rw [← ht]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    have hp := ground_sign h.proper hm h.repels.le x y
    by_cases hx : x ∈ L <;> by_cases hy : y ∈ L <;>
      simp [color,hx,hy] <;> linarith

theorem bulk (h : Connected g U) (hs : Alternating g L)
    {ρ : ℝ} (hp : 0 < ρ)
    (hl : Lᶜ.card + ρ * Fintype.card X ≤ (m:ℝ))
    (hr : (m:ℝ) + ρ * Fintype.card X ≤ L.card) :
    ρ^2 * (Fintype.card X:ℝ)^2 ≤ ∑ x, ∑ y, (groundG g m U x y).re := by
  have hw : 0 ≤ ρ * (Fintype.card X:ℝ) := by positivity
  have ha : Lᶜ.card ≤ m := by exact_mod_cast (show (Lᶜ.card:ℝ) ≤ m by linarith)
  have hb : m ≤ L.card := by exact_mod_cast (show (m:ℝ) ≤ L.card by linarith)
  rw [← mul_pow,sq]
  exact (mul_le_mul (by linarith : ρ * (Fintype.card X:ℝ) ≤ m-(Lᶜ.card:ℝ))
    (by linarith : ρ * (Fintype.card X:ℝ) ≤ L.card+1-(m:ℝ)) hw
    (by linarith)).trans (absolute_sum h hs ha hb)

end Magnet

end Exciton
