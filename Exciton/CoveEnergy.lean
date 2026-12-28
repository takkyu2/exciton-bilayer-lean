module

public import Exciton.CoveCross

/-! Sum squared energies without adding overlapping collars at different scales. -/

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


variable {I : Type} [Fintype I] {s₀ : Finset I} {k : I → ℕ} {p : I → E} {r : I → ℝ}

open Boreas

def SparseTimes (k : I → ℕ) := (∑ i, (1/2:ℝ)^k i) ≤ 4

theorem SparseTimes.total (h : SparseTimes k) (s₀ : Finset I) :
    ∑ i ∈ s₀, limit (k i) ≤ 1 := by
  have hh : ∑ i ∈ s₀, (1/2:ℝ)^k i ≤ 4 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans h
  have ht : 1 ≤ headroom := Real.one_le_exp_iff.mpr (by norm_num)
  simp only [limit,← sum_div]
  exact (div_le_iff₀ (by linarith : 0 < 256*headroom)).mpr (by linarith)

theorem SparseTimes.append (h : SparseTimes k)
    (hc : ∀ i ∈ s₀, |dot x (p i)| ≤ limit (k i)*‖x‖) :
    ‖∑ i ∈ s₀, p i‖^2 + (‖x‖^2/2-2) ≤ ‖(∑ i ∈ s₀, p i) + x‖^2 := by
  have hh : |dot x (∑ i ∈ s₀, p i)| ≤ ‖x‖ := by
    rw [map_sum]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum hc).trans
    rw [← sum_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.total _)
  rw [add_comm _ x,norm_add_sq_real]
  change _ ≤ _ + 2*dot x _ + _
  linarith only [(abs_le.mp hh).1,sq_nonneg (‖x‖-2)]

theorem SparseTimes.energy (h : SparseTimes k)
    (hc : ∀ i j, i ≠ j → k i ≤ k j → |dot (p j) (p i)| ≤ limit (k i)*‖p j‖)
    (hr : ∀ i, r i ≤ ‖p i‖^2/2 - 2 ∨ (r i = 0 ∧ p i = 0)) (s₀ : Finset I) :
    ∑ i ∈ s₀, r i ≤ ‖∑ i ∈ s₀, p i‖^2 := by
  classical
  induction s₀ using Finset.strongInductionOn with
  | _ s₀ ih =>
    rcases s₀.eq_empty_or_nonempty with rfl|hs
    · simp
    obtain ⟨j,hj,hm⟩ := exists_max_image _ k hs
    rw [← sum_erase_add _ r hj,← sum_erase_add _ p hj]
    have he := ih _ (erase_ssubset hj)
    rcases hr j with ht|⟨ht,hu⟩
    · exact (add_le_add he ht).trans (h.append (fun i hi => hc i j (ne_of_mem_erase hi)
        (hm i (mem_of_mem_erase hi))))
    rw [ht,hu,add_zero,add_zero]
    exact he

end Exciton.Glaze
