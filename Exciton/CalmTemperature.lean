module

public import Exciton.CalmEdge
public import Exciton.CalmWalk

/-! Choose the angle resolution and the lower coupling before the size of the box. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

variable {R k δ α : ℝ}

theorem resolution (hδ : 0 < δ) (R : ℝ) :
    ∃ T : ℕ, 0 < T ∧ R * (2 * Real.pi / T)^2 ≤ δ := by
  obtain ⟨T,hT⟩ := exists_nat_gt (max 1 (R*(2*Real.pi)^2 / δ))
  obtain ⟨ht,hu⟩ := max_lt_iff.mp hT
  have hp : 0 < (T:ℝ) := zero_lt_one.trans ht
  refine ⟨T,by exact_mod_cast hp,?_⟩
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hp)]
  have hh := (div_lt_iff₀ hδ).mp hu
  nlinarith [mul_le_mul_of_nonneg_left (show (T:ℝ) ≤ (T:ℝ)^2 by nlinarith) hδ.le]

omit [∀ i, NeZero (P i)] in
theorem NearCosine.edge (hw : NearCosine P K 0 ε W) (hd : 0 < δ)
    (hk : 0 < k) (hl : ∀ i, k ≤ K i) (hr : ∑ i, K i ≤ R*k)
    (B T : ℕ) [NeZero B] [NeZero T] (ht : R * (2 * Real.pi / T)^2 ≤ δ)
    (hc : ε + Real.log T ≤ δ*k) (o : Point N) (i : ι)
    (hshift : ∀ u, bulkPhase (B*T) W u (tip (u,i)) ≤
      bulkPhase (B*T) W o (tip (o,i)) + δ) :
    1 - bulkPhase (B*T) W o (tip (o,i)) ≤ 3*δ := by
  have hK := fun i => hk.le.trans (hl i)
  have hcost := hw.energy hK hr B T
  have h₁ := edge_bound hw.1 hK hcost o i hshift
  have h₂ := mul_le_mul_of_nonneg_right ht hk.le
  have h₃ := mul_le_mul_of_nonneg_right (hl i) hd.le
  exact le_of_mul_le_mul_left (by linarith) (hk.trans_le (hl i))

omit [∀ i, NeZero (P i)] in
theorem NearCosine.local_order (hw : NearCosine P K 0 ε W) (hd : 0 < δ)
    (hk : 0 < k) (hl : ∀ i, k ≤ K i) (hr : ∑ i, K i ≤ R*k)
    (B T : ℕ) [NeZero B] [NeZero T] (ht : R * (2 * Real.pi / T)^2 ≤ δ)
    (hc : ε + Real.log T ≤ δ*k)
    (hshift : ∀ o : Point N, ∀ i u, bulkPhase (B*T) W u (tip (u,i)) ≤
      bulkPhase (B*T) W o (tip (o,i)) + δ) (o u : Point N) :
    1 - bulkPhase (B*T) W o u ≤ (distance o u:ℝ)^2 * (3*δ) :=
  metric_bound hw.1 (by positivity) (fun o i =>
    hw.edge hd hk hl hr B T ht hc o i (hshift o i)) o u

end Torus

end Exciton
