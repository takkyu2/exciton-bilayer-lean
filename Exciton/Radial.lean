module

public import Exciton.Plane
public import Exciton.Gauge

/-! Logarithmic radial fields on periodic rectangles. The one-dimensional
estimates are adapted from quantum_bkt/QXY/Radial.lean (Kou Misaki, Apache-2.0). -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Plane
open Classical
def harmonicSum (d : ℕ) := ∑ k ∈ range d, (2 * (k : ℝ) + 1)⁻¹

theorem harmonic_nonneg (d : ℕ) : 0 ≤ harmonicSum d :=
  sum_nonneg fun _ _ => by positivity

theorem harmonic_succ (d : ℕ) : harmonicSum (d+1) =
    harmonicSum d + (2 * (d : ℝ) + 1)⁻¹ := sum_range_succ ..

theorem harmonic_log (d : ℕ) : Real.log (1 + (d : ℝ)) ≤ 2 * harmonicSum d := by
  induction d with
  | zero => simp [harmonicSum]
  | succ d ih =>
    rw [harmonic_succ, Nat.cast_succ, mul_add]
    have he := Real.log_le_sub_one_of_pos (show 0 < (1 + ((d : ℝ) + 1)) / (1 + d) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at he
    have h : (1 + ((d : ℝ) + 1)) / (1 + d) - 1 ≤ 2 * (2 * (d : ℝ) + 1)⁻¹ := by
      field_simp
      linarith
    linarith

theorem shell_step (d r : ℕ) (t : ℝ) :
    t * harmonicSum (min d (r+1)) - t * harmonicSum (min d r) =
      if r < d then t * (2 * (r : ℝ) + 1)⁻¹ else 0 := by
  split
  · next h => rw [min_eq_right h, min_eq_right h.le, harmonic_succ]; ring
  · next h => rw [min_eq_left (by omega), min_eq_left (by omega), sub_self]

theorem raw_step {d r s : ℕ} (t : ℝ) (h : r ≤ s) (h' : s ≤ r + 1) :
    (t * harmonicSum (min d s) - t * harmonicSum (min d r)) ^ 2 =
      ∑ k ∈ range d, if cuts k r s then (t * (2 * (k : ℝ) + 1)⁻¹)^2 else 0 := by
  rcases h.eq_or_lt with e|e
  · subst s
    have he (k : ℕ) : ¬ cuts k r r := by unfold cuts; omega
    simp [he]
  have he : s = r + 1 := by omega
  subst s
  have hc (k : ℕ) : cuts k r (r+1) ↔ k = r := by unfold cuts; omega
  simp only [shell_step, hc, sum_ite_eq', mem_range]
  split <;> simp

theorem raw_bound {d r s : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (h : r ≤ s)
    (h' : s ≤ r + 1) :
    |t * harmonicSum (min d s) - t * harmonicSum (min d r)| ≤ 1 := by
  rcases h.eq_or_lt with e|e
  · rw [e, sub_self, abs_zero]; exact zero_le_one
  rw [show s = r + 1 by omega, shell_step]
  split
  · rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right ht (inv_le_one_of_one_le₀ (by simp))).trans ht'
  · simp


variable {L M : ℕ} [NeZero L] [NeZero M]
def shell (d : ℕ) (t : ℝ) (x : Site L M) := t * harmonicSum (min d (radius x))

theorem shell_sq (w : Edge L M → ℝ) (d : ℕ) (t : ℝ) (e : Edge L M) :
    grad (grid w) (shell d t) e ^ 2 = ∑ k ∈ range d,
      if e ∈ boundary L M k then (t * (2 * (k : ℝ) + 1)⁻¹)^2 else 0 := by
  simp only [boundary, mem_filter, mem_univ, true_and, grad, grid, shell]
  rcases le_total (radius e.1) (radius (tip e)) with h|h
  · exact raw_step t h (radius_step ..).1
  · rw [sub_sq_comm]
    simp_rw [cut_swap _ (radius e.1) (radius (tip e))]
    exact raw_step t h (radius_step ..).2

theorem shell_bound (w : Edge L M → ℝ) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (e : Edge L M) : |grad (grid w) (shell d t) e| ≤ 1 := by
  unfold grad grid shell
  rcases le_total (radius e.1) (radius (tip e)) with h|h
  · exact raw_bound ht ht' h (radius_step ..).1
  · rw [abs_sub_comm]
    exact raw_bound ht ht' h (radius_step ..).2

theorem shell_energy (w : Edge L M → ℝ) (d : ℕ) (t : ℝ) :
    ∑ e, grad (grid w) (shell d t) e ^ 2 ≤ 4 * t ^ 2 * harmonicSum d := by
  simp only [shell_sq,harmonicSum,Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have hc : ((boundary L M k).card : ℝ) ≤ 4 * (2 * k + 1 : ℝ) := by
    exact_mod_cast boundary_card L M k
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq ?_
  field_simp

omit [NeZero L] [NeZero M] in
theorem grad_translate (w : Edge L M → ℝ) (x : Site L M) (u : Site L M → ℝ)
    (e : Edge L M) :
    grad (grid w) (fun z => u (z-x)) e = grad (grid w) u (e.1-x,e.2) := by
  simp only [grad,grid,tip]
  rw [add_sub_right_comm]

theorem translated_energy (w : Edge L M → ℝ) (x : Site L M) (d : ℕ) (t : ℝ) :
    ∑ e, grad (grid w) (fun z => shell d t (z-x)) e ^ 2 ≤ 4 * t ^ 2 * harmonicSum d := by
  refine le_trans (le_of_eq ?_) (shell_energy w d t)
  let σ := Equiv.prodCongr (Equiv.subRight x) (Equiv.refl Bool)
  exact Fintype.sum_equiv σ _ _ (fun e => by rw [grad_translate]; rfl)

end Plane
end Exciton
