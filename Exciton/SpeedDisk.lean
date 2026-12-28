module

public import Exciton.Aperture

/-! Differentiation radius for twists, allowing the inverse temperature times the hopping to diverge. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Weak
set_option backward.isDefEq.respectTransparency false

open Expansion
open scoped ComplexConjugate Kronecker
variable {X E Y : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {g : Net X E} {Ω I T : Finset E} {m d n C Δ : ℕ} {U β b t x : ℝ} {A B : E → ℝ}
    {a : X → Y} {z : ℂ} {y : E → ℂ} {f f' : E → ℝ}


def speedDisk (Ω : Finset E) (Δ : ℕ) (β t : ℝ) := disk Ω / (1 + gain Δ β t)

omit [Fintype E] [DecidableEq E] in
theorem speedDisk_pos (Ω : Finset E) (Δ : ℕ) (β : ℝ) (ht : 0 ≤ t) :
    0 < speedDisk Ω Δ β t :=
  div_pos (disk_pos _) (by linarith [gain_nonneg Δ β ht])

omit [Fintype E] [DecidableEq E] in
theorem speedDisk_le (Ω : Finset E) (Δ : ℕ) (β : ℝ) (ht : 0 ≤ t) :
    speedDisk Ω Δ β t ≤ disk Ω :=
  div_le_self (disk_pos _).le (le_add_of_nonneg_right (gain_nonneg Δ β ht))

omit [DecidableEq E] in
theorem aperture (m : ℕ) (U : ℝ) (ha : Twist Ω A) (hb : Twist Ω B)
    (ht : 0 ≤ t) (ht' : ∀ i ∈ Ω, |g.amp i| ≤ t)
    (hz : ‖z‖ ≤ speedDisk Ω Δ β t) : Aperture g Ω m U β A B z (2*Δ) := by
  intro y hy
  rw [active,active,add_sub_add_comm,matrix,matrix,add_sub_add_left_eq_sub,
    ← sum_sub_distrib,← sum_sub_distrib]
  have he : ∑ e, (bond g m β A B z e - bond g m β A B 0 e) =
      ∑ e ∈ Ω, (bond g m β A B z e - bond g m β A B 0 e) := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp [bond,phase,ha.1 i hi,hb.1 i hi]
  rw [he,← sum_add_distrib]
  have hid (a b : Mat (Sector X m)) (v : ℂ) :
      a - b + ((v-1) • a - (v-1) • b) = v • (a-b) := by module
  simp only [hid]
  have hh (i : E) (hi : i ∈ Ω) :
      Bound (y i • (bond g m β A B z i - bond g m β A B 0 i)) (disk Ω) := by
    have hz' := (hz.trans (speedDisk_le _ _ _ ht)).trans (disk_le Ω)
    apply ((bond_delta g m β (ha.2 i hi) (hb.2 i hi) hz').smul _).mono
    rw [← mul_assoc,mul_comm _ ‖z‖]
    have hh := (le_div_iff₀ (by linarith [gain_nonneg Δ β ht] : 0 < 1 + gain Δ β t)).mp hz
    refine le_trans ?_ hh
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    unfold gain
    have := hy i hi
    have hr := (norm_nonneg _).trans this
    gcongr
    · norm_num
    exact ht' i hi
  apply (Bound.sum Ω (r := fun _ => disk Ω) hh).mono
  rw [sum_const,nsmul_eq_mul,disk,← mul_div_assoc,div_le_iff₀ (by positivity)]
  simp

end Exciton.Weak
