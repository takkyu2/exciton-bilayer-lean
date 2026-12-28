module

public import Exciton.Current

/-! Uniform control for an analytic twist on a small disk. Only selected bonds carry the twist. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Weak
open Expansion NormedSpace

variable {X E : Type} [Fintype X] [DecidableEq X] {g : Net X E} {m Δ : ℕ}
variable {A B : E → ℝ} {Ω : Finset E} {e : E} {β a : ℝ} {z : ℂ}

def Narrow (g : Net X E) (β : ℝ) (Ω : Finset E) (Δ : ℕ) :=
  ∀ i ∈ Ω, 12 * |β| * |g.amp i| ≤ allowance (2*Δ)

def Twist (Ω : Finset E) (A : E → ℝ) := (∀ i ∉ Ω, A i = 0) ∧ (∀ i ∈ Ω, |A i| ≤ 1)
def disk (Ω : Finset E) := 1 / (Ω.card + 1 : ℝ)

theorem disk_pos (Ω : Finset E) : 0 < disk Ω := by unfold disk; positivity

theorem disk_le (Ω : Finset E) : disk Ω ≤ 1 := by
  rw [disk,div_le_iff₀ (by positivity)]
  simp

theorem phase_delta (t : ℝ) (ha : |a| ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖phase t a z - phase t a 0‖ ≤ 2 * |t| * ‖z‖ := by
  have h : ‖(a * Complex.I) * z‖ ≤ ‖z‖ := by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  rw [phase,phase,← mul_sub,mul_zero,Complex.exp_zero,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((Complex.norm_exp_sub_one_le (h.trans hz)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))) (abs_nonneg t)).trans_eq ?_
  ring

theorem phase_le (t : ℝ) (ha : |a| ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖phase t a z‖ ≤ 3 * |t| := by
  have h := phase_delta t ha hz
  have h₀ : ‖phase t a 0‖ = |t| := by simp [phase]
  have he := norm_sub_norm_le (phase t a z) (phase t a 0)
  nlinarith [abs_nonneg t]

theorem speed_le (t : ℝ) (ha : |a| ≤ 1) (hz : ‖z‖ ≤ 1) : ‖speed t a z‖ ≤ 3 * |t| := by
  rw [speed,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans (phase_le t ha hz)

theorem bond_disk (g : Net X E) (m : ℕ) (β : ℝ) (ha : |A e| ≤ 1) (hb : |B e| ≤ 1)
    (hz : ‖z‖ ≤ 1) : Bound (bond g m β A B z e) (12 * |β| * |g.amp e|) := by
  unfold bond
  apply (((link_bound ..).add (link_bound ..)).real β).mono
  have h := add_le_add (add_le_add (phase_le (g.amp e) ha hz)
    (phase_le (g.amp e) ((abs_neg _).trans_le hb) hz))
    (add_le_add (phase_le (g.amp e) ((abs_neg _).trans_le ha) hz)
      (phase_le (g.amp e) hb hz))
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg β)).trans_eq (by ring)

theorem current_disk (g : Net X E) (m : ℕ) (β : ℝ) (ha : |A e| ≤ 1) (hb : |B e| ≤ 1)
    (hz : ‖z‖ ≤ 1) : Bound (current g m β A B z e) (12 * |β| * |g.amp e|) := by
  unfold current
  apply (((link_bound ..).add (link_bound ..)).real β).mono
  have h := add_le_add (add_le_add (speed_le (g.amp e) ha hz)
    (speed_le (g.amp e) ((abs_neg _).trans_le hb) hz))
    (add_le_add (speed_le (g.amp e) ((abs_neg _).trans_le ha) hz)
      (speed_le (g.amp e) hb hz))
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg β)).trans_eq (by ring)

theorem link_sub (m : ℕ) (x y : X) (a b c d : ℂ) :
    link m x y a b - link m x y c d = link m x y (a-c) (b-d) := by
  simp only [link,sub_smul]
  abel

theorem bond_delta (g : Net X E) (m : ℕ) (β : ℝ) (ha : |A e| ≤ 1) (hb : |B e| ≤ 1)
    (hz : ‖z‖ ≤ 1) :
    Bound (bond g m β A B z e - bond g m β A B 0 e) (8 * |β| * |g.amp e| * ‖z‖) := by
  rw [bond,bond,← smul_sub,add_sub_add_comm,link_sub,link_sub]
  apply (((link_bound ..).add (link_bound ..)).real β).mono
  have h := add_le_add (add_le_add (phase_delta (g.amp e) ha hz)
    (phase_delta (g.amp e) ((abs_neg _).trans_le hb) hz))
    (add_le_add (phase_delta (g.amp e) ((abs_neg _).trans_le ha) hz)
      (phase_delta (g.amp e) hb hz))
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg β)).trans_eq (by ring)

theorem allow_le (C : ℕ) : allowance C ≤ 1 := by
  rw [allowance,div_le_iff₀ (by linarith [radius_gt C])]
  linarith [radius_gt C]

theorem matrix_disk [Fintype E] (m : ℕ) (U : ℝ) (ha : Twist Ω A) (hb : Twist Ω B)
    (hw : Narrow g β Ω Δ) (hz : ‖z‖ ≤ disk Ω) :
    Bound (matrix g m U β A B z - matrix g m U β A B 0) 1 := by
  rw [matrix,matrix,add_sub_add_left_eq_sub,← sum_sub_distrib]
  have he : ∑ e, (bond g m β A B z e - bond g m β A B 0 e) =
      ∑ e ∈ Ω, (bond g m β A B z e - bond g m β A B 0 e) := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp [bond,phase,ha.1 i hi,hb.1 i hi]
  rw [he]
  have hh (i : E) (hi : i ∈ Ω) : Bound (bond g m β A B z i - bond g m β A B 0 i)
      (disk Ω) := by
    apply (bond_delta g m β (ha.2 i hi) (hb.2 i hi) (hz.trans (disk_le Ω))).mono
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hz
    nlinarith [(hw i hi).trans (allow_le _),mul_nonneg (abs_nonneg β) (abs_nonneg (g.amp i))]
  apply (Bound.sum Ω (r := fun _ => disk Ω) hh).mono
  rw [sum_const,nsmul_eq_mul,disk,← mul_div_assoc,div_le_iff₀ (by positivity)]
  simp

end Weak
end Exciton
