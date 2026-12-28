module

public import Exciton.MicaMove

/-! Sensitivity of the normalized mixed column to any finite number of separated shifts. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

open Bath Function
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]
    {R : I → I → ℝ} {d₀ d₁ : I → ℝ} {ρ r₀ : (I → T) → ℝ} {q : (I → T) → E}
    {V : I → T → E} {k : I → T → ℝ}
    {P Q : I → E →ₗ[ℝ] E} {α β γ : ℝ}

omit [Nonempty T] in
theorem levy_test (ρ r : (I → T) → ℝ) (q : (I → T) → E) (y : E) :
    dot y (levy ρ r q) = covar ρ r (reading q y) := by
  rw [levy,map_sub,map_sum,map_smul,smul_eq_mul,dot_bias]
  simp only [covar,Bath.avg,reading,map_smul,smul_eq_mul]

theorem levy_bound (hp : Influence ρ R) (hs : Small R d₀)
    (hb : ∀ i, d₀ i * d₁ i = 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : Bath.energy d₀ (osc r₀) ≤ u^2) (hg : Sensitive M d₁ q v)
    (hw : ∀ x y, dot x (W y) = dot (W x) y) (hm : ∀ x, M (W x) = x) :
    ‖W (levy ρ r₀ q)‖ ≤ 2*u*v := by
  let z := W (levy ρ r₀ q)
  have hh := hp.cov_bound hs hb hu (mul_nonneg hv (norm_nonneg _)) hf (hg (W z))
  rw [← levy_test,← hw,hm,show W (levy ρ r₀ q) = z by rfl,dot_self,
    abs_of_nonneg (sq_nonneg _)] at hh
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz,norm_zero]
    positivity
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hz)
  change ‖z‖ * ‖z‖ ≤ _
  linarith only [hh]

theorem Layer.local_cost (h : Layer P Q L V H R α β) (hr : Traced r b)
    (hq : ∀ i x, ‖Q i (b x)‖ ≤ ‖Q i (L z)‖) (ho : Overlap Q L W d₀ β) (x : E) :
    Bath.energy d₀ (osc (fun σ => r (L x+Bath.total V σ))) ≤ (α*β*‖W z‖)^2 := by
  have he (i : I) : osc (fun σ => r (L x+Bath.total V σ)) i ≤ ‖Q i (L z)‖*α := by
    apply osc_le
    intro σ t
    obtain ⟨s,hs⟩ := line_mean (hr.slope (L x+Bath.total V σ) (V i t-V i (σ i)))
    simp only [one_smul,zero_smul,add_zero] at hs
    rw [abs_sub_comm,Bath.total_change,← add_assoc,hs,dot_swap,← h.test.dual i]
    exact (dot_abs ..).trans (mul_le_mul (hq _ _) (h.test.small ..) (norm_nonneg _) (norm_nonneg _))
  have hk := mul_le_mul_of_nonneg_right (ho z) (sq_nonneg α)
  unfold Bath.energy at *
  rw [sum_mul] at hk
  refine (sum_le_sum (fun i _ => ?_)).trans (hk.trans (le_of_eq (by ring)))
  simp only [mul_pow]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← mul_pow]; exact pow_le_pow_left₀ (osc_nn ..) (he i) _)
    (sq_nonneg _)

end Exciton.Glaze
