module

public import Exciton.ReefLocal
public import Exciton.VortRadian

/-! Control the disk heights by the sum of the absolute changes of lifted angles. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

namespace Trails
open Spread Knots
variable {ε : ℝ} {W : (Point N → ℝ) → ℝ} {i : Point N} {k : ℕ}


def Wound (A : Edge N → ℝ) (t : Point N → ℝ) :=
  ∃ n : Edge N → ℤ, A = fun e => slope t e - n e * (2*Real.pi)

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem Wound.slope_self (t : Point N → ℝ) : Wound (slope t) t :=
  ⟨0,by simp⟩

theorem Wound.eval {A : Edge N → ℝ} {t : Point N → ℝ} (h : Wound A t)
    {H : (Edge N → ℝ) → ℝ} (hh : ∀ x i, H (x+Pi.single i (2*Real.pi)) = H x) :
    H A = H (slope t) := by
  obtain ⟨n,rfl⟩ := h
  exact Boreas.Vortex.all_turns hh _ _

theorem wound_change (he : 0 ≤ ε) (hw : LocalSeries (I:=Point N) distance ε W)
    {A B : Edge N → ℝ} {t u : Point N → ℝ} (ha : Wound A t) (hb : Wound B u) :
    |W t - W u| ≤ 64*ε*(volume ι)^3*∑ e, |A e - B e| := by
  obtain ⟨m,H,hh,hf⟩ := hw
  let G := fun a => W 0 + ∑ i, ∑ k ∈ range (m+1), transfer (H i k) i k a
  have hg (a : Edge N → ℝ) (e : Edge N) : G (a+Pi.single e (2*Real.pi)) = G a := by
    unfold G
    simp_rw [fun i k => transfer_shift (hh i k) a e]
  have hq (t : Point N → ℝ) : G (slope t) = W t := by
    unfold G
    simp_rw [fun i k => transfer_slope (hh i k) t]
    exact (hf t).symm
  rw [← hq t,← hq u,← ha.eval hg,← hb.eval hg,mul_sum]
  have ht (a : Edge N → ℝ) (e : Edge N) (v : ℝ) :
      |G (a + Pi.single e v) - G a| ≤ 64*ε*(volume ι)^3*|v| := by
    unfold G
    simp only [add_sub_add_left_eq_sub,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ =>
        transfer_osc he (hh i k) a e v)).trans ?_)
    simp only [← sum_mul,← mul_sum]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_budget he m e e)
      (by norm_num : (0:ℝ) ≤ 4)) (abs_nonneg _)).trans_eq ?_
    rw [toll,show fall e.1 e.1 = 1 by simp [fall,distance_same]]
    ring
  simpa only [show B+(A-B) = A by abel,Pi.sub_apply] using
    from_one (g:=G) (u:=A-B) (c:=fun e => 64*ε*(volume ι)^3*|(A-B) e|)
      (fun a e => ht a e _) B

end Trails

end Torus


end Exciton
