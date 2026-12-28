module

public import Exciton.ExactLevel

/-! An affine family with a uniform isolated bottom cannot leave a flat interval. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Magnet
open scoped ComplexOrder ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {A B D : Mat I} {W : ℝ → Mat I}
  {c s t g r : ℝ} {v : I → ℂ}


variable [Nonempty I]

theorem constant_direction (h : ∀ t, (W t).IsHermitian)
    (ha : ∀ t, W t = W 0 + t • D) (hb : ∀ t : ℝ, |t| ≤ 1/4 → bottom (h t) = c) :
    ∃ v : I → ℂ, v ≠ 0 ∧ ∀ t, W t *ᵥ v = c • v := by
  obtain ⟨v,hv,he⟩ := choose_ground (h 0)
  rw [hb 0 (by norm_num)] at he
  have hp (t : ℝ) : (t • D) *ᵥ v = (W t - c • 1) *ᵥ v := by
    rw [ha t,sub_mulVec,add_mulVec,he,smul_mulVec c,one_mulVec,add_sub_cancel_left]
  have hs (t : ℝ) (ht : |t| ≤ 1/4) : 0 ≤ star v ⬝ᵥ ((t • D) *ᵥ v) := by
    rw [hp t,← hb t ht]; exact (lowest_psd (h t)).dotProduct_mulVec_nonneg _
  have hn := hs (-(1/4)) (by norm_num)
  rw [neg_smul,neg_mulVec,dotProduct_neg,neg_nonneg] at hn
  have hz := le_antisymm hn (hs (1/4) (by norm_num))
  rw [hp (1/4),← hb (1/4) (by norm_num)] at hz
  have hk := (lowest_psd (h (1/4))).dotProduct_mulVec_zero_iff.mp hz
  rw [hb (1/4) (by norm_num),← hp _,smul_mulVec] at hk
  have hd : D *ᵥ v = 0 := (smul_eq_zero.mp hk).resolve_left (by norm_num)
  exact ⟨v,hv,fun t => by rw [ha t,add_mulVec,he,smul_mulVec,hd,smul_zero,add_zero]⟩

theorem no_cross (h : ∀ t, (W t).IsHermitian)
    (ha : ∀ t, W t = W 0 + t • D) (hb : ∀ t : ℝ, |t| ≤ 1/4 → bottom (h t) = c)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, Isolated (h t) (1/2000)) :
    bottom (h 1) = c := by
  obtain ⟨v,hv,he⟩ := constant_direction h ha hb
  have hd : D.IsHermitian := by
    have ht := (h 1).sub (h 0)
    rwa [ha 1,one_smul,add_sub_cancel_left] at ht
  obtain ⟨n,hn⟩ := exists_nat_gt (2000*|bottom hd|)
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hk : -(1/2000:ℝ) < (1/(n:ℝ))*bottom hd := by
    rw [one_div (n:ℝ),lt_inv_mul_iff₀ hp]
    linarith [neg_le_abs (bottom hd)]
  have ht (k : ℕ) (hkn : k ≤ n) : bottom (h (k/(n:ℝ))) = c := by
    induction k with
    | zero => simpa using hb 0 (by norm_num)
    | succ k ih =>
      have hu : ((k+1:ℕ):ℝ)/n ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast hkn)⟩
      apply hold_level _ hv (he _) (hg _ hu)
      have hx := bottom_step (h (k/(n:ℝ))) hd (by positivity : (0:ℝ) ≤ 1/n)
        (h (((k+1:ℕ):ℝ)/n)) (by
          rw [ha (((k+1:ℕ):ℝ)/n),ha (k/(n:ℝ)),Nat.cast_add,Nat.cast_one,add_div,
            add_smul,add_assoc])
      rw [ih (by omega)] at hx
      linarith only [hk,hx]
  simpa only [div_self hp.ne'] using ht n le_rfl

end Exciton.Cold
