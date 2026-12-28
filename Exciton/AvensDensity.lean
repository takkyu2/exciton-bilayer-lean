module

public import Exciton.AvensSum

/-! Near a constant configuration the exact logarithmic error costs the cosine energy and one volume-free remainder. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

open Trails Knots
variable {m a c : ℝ} {H B : (Point N → ℝ) → ℝ}
    {D : Point N → Point N → (Point N → ℝ) → ℝ}


omit [∀ i, NeZero (P i)] in
theorem JointAngles.log_ratio (h : JointAngles P K 0 ε W D)
    (he : ε ≤ 1/2) (hp : 0 ≤ ε) (hd : Fintype.card ι ≤ 3) (t : Point N → ℝ) :
    |Real.log (W t) - Real.log (W 0) + spinCost P K 0 t| ≤ 4128*ε*circleCost t+4*ε := by
  obtain ⟨n,hn,a,c,ha,hc,H,B,p,q,T,hB,_,_,hs,hw,_⟩ := h
  have h₁ (v : Point N → ℝ) (l : Fin n) := ((hB l).2.2.2.2 v).1
  have h₂ (v : Point N → ℝ) : 0 < ∑ l, B l v := sum_pos (fun l _ => h₁ v l) univ_nonempty
  have h₃ := log_sum_diff (x:=fun l => B l t) (y:=fun l => B l 0) (h₁ t) (h₁ 0) (fun l =>
    (hB l).log_diff ha he hp hd (fun v => (hs rfl l v).1) t)
  have hv (v : Point N → ℝ) :
      Real.log (W v) = Real.log c - spinCost P K 0 v + Real.log (∑ l, B l v) := by
    rw [hw,Real.log_mul (by positivity) (h₂ v).ne',Real.log_mul hc.ne' (Real.exp_pos _).ne',
      Real.log_exp,sub_eq_add_neg]
  rw [hv,hv,show spinCost (N:=N) P K 0 0 = 0 by simp [spinCost]]
  convert h₃ using 2
  ring

omit [∀ i, NeZero (P i)] in
theorem JointAngles.log_energy (h : JointAngles P K 0 ε W D)
    (he : ε ≤ 1/2) (hp : 0 < ε) (hd : Fintype.card ι ≤ 3)
    (hK : ∀ i, 1/ε ≤ K i) (t : Point N → ℝ) :
    |Real.log (W t) - Real.log (W 0) + spinCost P K 0 t| ≤
      4128*ε^2*spinCost P K 0 t+4*ε := by
  have h₁ : circleCost t ≤ ε * spinCost P K 0 t := by
    have h₂ := mul_le_mul_of_nonneg_left (circle_lower P hK t) hp.le
    rwa [← mul_assoc,mul_one_div,div_self hp.ne',one_mul] at h₂
  exact (h.log_ratio he hp.le hd t).trans (add_le_add_left
    ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4128*ε)).trans_eq (by ring)) _)


end Torus

end Exciton
