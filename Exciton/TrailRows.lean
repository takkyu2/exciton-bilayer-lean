module

public import Exciton.TrailBudget

/-! Uniform operator bound for the mixed differences in edge variables. -/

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

def rate (ι : Type) [Fintype ι] (ε : ℝ) :=
  16 * ε * (volume ι)^4 * Fintype.card ι

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem toll_nn (he : 0 ≤ ε) (e f : Edge N) : 0 ≤ toll ε e f :=
  mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (volume_nn ι) _)) (fall_nn _ _)

theorem toll_rev (ε : ℝ) (e f : Edge N) : toll ε e f = toll ε f e := by
  rw [toll,toll,fall_rev]

theorem toll_row (he : 0 ≤ ε) (e : Edge N) : ∑ f, toll ε e f ≤ rate ι ε := by
  rw [Fintype.sum_prod_type]
  simp only [toll,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have ha := volume_nn ι
  convert mul_le_mul_of_nonneg_left (show ∑ i, fall e.1 i ≤ volume ι from geometric e.1)
    (show 0 ≤ (Fintype.card ι:ℝ)*(16*ε*(volume ι)^3) by positivity) using 1
  · ring
  unfold rate
  ring

theorem energy {H : (Edge N → ℝ) → ℝ} (he : 0 ≤ ε) (hh : FlatBound H (toll ε))
    (A B : Edge N → ℝ) : |H (A+B)+H (A-B)-2*H A| ≤ rate ι ε * ∑ e, (B e)^2 := by
  have hb := hh.bilinear (A-B) B B
  have hs := weighted_bound (A:=B) (B:=B) (toll_nn he) (toll_row he)
    (fun f => by simp_rw [fun e => toll_rev ε e f]; exact toll_row he f)
  have hi : diff H (A-B+B) B - diff H (A-B) B = H (A+B)+H (A-B)-2*H A := by
    simp only [diff,sub_add_cancel]
    ring
  rw [hi] at hb
  exact (hb.trans hs).trans_eq (by ring)

end Trails

end Torus

end Exciton
