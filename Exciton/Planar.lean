module

public import Exciton.Occupation

/-! Subextensive occupations, uniformly over couplings, fillings, twists and aspect ratios in dimension two. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus

open Plane Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → ℕ}
    [∀ i, NeZero (S i)] {m : ℕ} {t β : ℝ}

theorem square_rows (hi : Fintype.card ι = 2) (hs : ∀ i, 3 ≤ S i) (w : Edge S → ℝ)
    (ht : 0 ≤ t) (hw : ∀ i, |w i| ≤ t) (hm : m ≤ Fintype.card (Point S))
    (U : ℝ) (hb : 0 ≤ β) (A : Edge S → ℝ) (x : Point S) (k : ℕ) :
    ∑ y, ‖G (grid w) m U β A x y‖ ≤ (2*(k:ℝ)+1)^2 +
    (1+(k:ℝ)) ^ (-exponent t β) * Fintype.card (Point S) := by
  let e := Fintype.equivOfCardEq (α := Bool) (β := ι) (by simp [hi])
  let σ := (chart e S).trans (Equiv.subRight (chart e S x))
  let B := Plane.ball (S (e false)) (S (e true)) k
  let b := (1+(k:ℝ)) ^ (-exponent t β)
  have hb' : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have h (y : Point S) :
      ‖G (grid w) m U β A x y‖ ≤ (if σ y ∈ B then (1:ℝ) else 0) + b := by
    split
    · exact (G_le_one (grid w) hm U β A x y).trans (le_add_of_nonneg_right hb')
    · next hn =>
      have hk : k ≤ radius (σ y) := by simp [B,Plane.ball] at hn; omega
      rw [zero_add]
      refine (radial e hs w ht hw hm U hb A x y).trans ?_
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact add_le_add_right (Nat.cast_le.mpr hk) _)
        (neg_nonpos.mpr (exponent_pos ht hb).le)
  have hh := σ.sum_comp (fun z => if z ∈ B then (1:ℝ) else 0)
  refine (sum_le_sum (fun y _ => h y)).trans ?_
  rw [sum_add_distrib,hh,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_univ,mul_one,mul_comm _ b]
  exact add_le_add_left (by exact_mod_cast ball_card _ _ k) _

theorem plane_occupation (ht : 0 ≤ t) (hb : 0 ≤ β) {ε : ℝ} (he : 0 < ε) :
    ∃ V₀ : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι = 2 →
      ∀ (S : ι → ℕ) [∀ i, NeZero (S i)], (∀ i, 3 ≤ S i) → V₀ ≤ Fintype.card (Point S) →
      ∀ w : Edge S → ℝ, (∀ e, |w e| ≤ t) → ∀ m, m ≤ Fintype.card (Point S) →
      ∀ U : ℝ, ∀ A : Edge S → ℝ, ∀ μ : ℂ, ∀ v, v ≠ 0 →
        Matrix.of (G (grid w) m U β A) *ᵥ v = μ • v →
          ‖μ‖ < ε * Fintype.card (Point S) := by
  have htop : Tendsto (fun k : ℕ => 1 + (k : ℝ)) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,add_comm] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hp := (tendsto_rpow_neg_atTop (exponent_pos ht hb)).comp htop
  obtain ⟨k,hk⟩ := (hp.eventually (gt_mem_nhds (half_pos he))).exists
  have hv := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop ((2 * (k:ℝ) + 1)^2)
  obtain ⟨V₀,hV₀⟩ := eventually_atTop.1 (hv.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨V₀,?_⟩
  intro ι _ _ hi S _ hS hV w hw m hm U A l v hne hv'
  refine (mode_bound (W := Matrix.of (G (grid w) m U β A))
    (fun x => square_rows hi hS w ht hw hm U hb A x k) hne hv').trans_lt ?_
  have hpos : 0 < (Fintype.card (Point S) : ℝ) := by positivity
  have ht' := add_lt_add ((div_lt_iff₀ hpos).mp (hV₀ _ hV))
    (mul_lt_mul_of_pos_right hk hpos)
  rw [← add_mul,add_halves] at ht'
  exact ht'

end Torus

end Exciton
