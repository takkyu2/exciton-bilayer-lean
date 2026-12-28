module

public import Exciton.ShoalSum

/-! An exponential site-wise response gives a summable bound in the rooted edge coordinates. -/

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


variable {A B : Edge N → ℝ} {t u : Point N → ℝ} {j : Point N} {E : Type}
    {G : (Point N → ℝ) → E}

theorem from_norm {I : Type} [Fintype I] [DecidableEq I] {f : (I → ℝ) → ℂ} {c : I → ℝ}
    (h : ∀ a i v, ‖f (a+Pi.single i v) - f a‖ ≤ c i * |v|) (a b : I → ℝ) :
    ‖f (a+b) - f a‖ ≤ ∑ i, c i * |b i| := by
  have he := from_one (g:=fun t => ‖f t-f a‖) (u:=b) (c:=fun i => c i*|b i|)
    (fun t i => (abs_norm_sub_norm_le ..).trans (by
      rw [sub_sub_sub_cancel_right]; exact h t i _)) a
  rwa [sub_self,norm_zero,sub_zero,abs_of_nonneg (norm_nonneg _)] at he

theorem rooted_change {f : (Point N → ℝ) → ℂ} (he : 0 ≤ ε) (i : Point N)
    (h : ∀ t j v, |v| < 1/2 →
      ‖f (t+Pi.single j v) - f t‖ ≤ ε * (1/2:ℝ)^distance i j * |v|)
    (A B : Edge N → ℝ) :
    ‖f (rooted i A) - f (rooted i B)‖ ≤ ε * volume ι * ∑ e, fall i e.1 * |A e-B e| := by
  have hs (t j v) : ‖f (t+Pi.single j v) - f t‖ ≤ ε * (1/2:ℝ)^distance i j * |v| := by
    have ht := global_coordinate (g:=fun a => ‖f a-f t‖) (i:=j)
      (c:=ε * (1/2:ℝ)^distance i j) (fun x v hv => (abs_norm_sub_norm_le ..).trans
        (by rw [sub_sub_sub_cancel_right]; exact h x j v hv)) t v
    rwa [sub_self,norm_zero,sub_zero,abs_of_nonneg (norm_nonneg _)] at ht
  have hb (D : Edge N → ℝ) (e : Edge N) (v : ℝ) :
      ‖f (rooted i (D+Pi.single e v)) - f (rooted i D)‖ ≤
        ε * volume ι * fall i e.1 * |v| := by
    rw [rooted_add]
    refine (from_norm (c:=fun j => ε * (1/2:ℝ)^distance i j) hs _ _).trans ?_
    simp only [mul_assoc,← mul_sum]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (rooted_sum i e v) he
  have ht := from_norm (f:=fun D => f (rooted i D))
    (c:=fun e => ε * volume ι * fall i e.1) hb B (A-B)
  simpa only [show B+(A-B) = A by abel,Pi.sub_apply,mul_assoc,mul_sum] using ht

end Trails

end Torus


end Exciton
