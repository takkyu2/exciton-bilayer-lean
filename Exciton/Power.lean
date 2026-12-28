module

public import Exciton.Radial

/-! Arbitrary spatial modulation, arbitrary fixed U, no translation-invariance assumption.
The choice of exponent and the near/far split adapt quantum_bkt/QXY/Power.lean
(Kou Misaki, Apache-2.0) to a canonical, signed, rectangular two-layer problem. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Plane
open Filter Topology
variable {L M m : ℕ} [NeZero L] [NeZero M] {t β : ℝ}

def exponent (t β : ℝ) := 1 / (64 * (1 + β*t))
theorem exponent_pos (ht : 0 ≤ t) (hb : 0 ≤ β) : 0 < exponent t β := by
  unfold exponent
  positivity

theorem radial_upper (hL : 3 ≤ L) (hM : 3 ≤ M) (w : Edge L M → ℝ)
    (ht : 0 ≤ t) (hw : ∀ e, |w e| ≤ t) (hm : m ≤ L*M) (U : ℝ) (hb : 0 ≤ β)
    (A : Edge L M → ℝ) (x y : Site L M) :
    ‖G (grid w) m U β A x y‖ ≤ (1 + (radius (y-x) : ℝ)) ^ (-exponent t β) := by
  let d := radius (y-x)
  let a := 4 * exponent t β
  let u (z : Site L M) := shell d a (z-x)
  have he := exponent_pos ht hb
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    unfold a exponent
    field_simp
    nlinarith [mul_nonneg ht hb]
  have hprice : 8 * (β * t) * a ≤ 1 / 2 := by
    unfold a exponent
    field_simp
    linarith
  have hu (e : Edge L M) : |grad (grid w) u e| ≤ 1 := by
    rw [show u = fun z => shell d a (z-x) from rfl,grad_translate]
    exact shell_bound w d ha ha' _
  have hd : u y - u x = a * harmonicSum d := by simp [u,shell,d,harmonicSum]
  refine (gauge_dirichlet (proper hL hM w) (by rwa [card_site]) U hb A x y u hu hw).trans ?_
  rw [hd,Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  have hE := mul_le_mul_of_nonneg_left (translated_energy w x d a)
    (show 0 ≤ 2*β*t by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hprice (mul_nonneg ha (harmonic_nonneg d))
  have h₂ := mul_le_mul_of_nonneg_left (harmonic_log d) he.le
  refine (sub_le_sub hE (le_refl (a * harmonicSum d))).trans ?_
  change _ ≤ Real.log (1+(d:ℝ)) * _
  unfold a at h₁ ⊢
  linarith only [h₁,h₂]

theorem algebraic_upper (hL : 3 ≤ L) (hM : 3 ≤ M) (w : Edge L M → ℝ)
    (ht : 0 ≤ t) (hw : ∀ e, |w e| ≤ t) (hm : m ≤ L*M) (U : ℝ) (hb : 0 ≤ β)
    (A : Edge L M → ℝ) (x y : Site L M) :
    ‖G (grid w) m U β A x y‖ ≤
      (1 + (dist x y : ℝ)) ^ (-(1 / (128 * (1 + β*t)))) := by
  have hd : (dist x y : ℝ) ≤ 2 * radius (y-x) := by
    exact_mod_cast (show dist x y ≤ 2 * radius (y-x) by
      simp only [dist,radius,Prod.fst_sub,Prod.snd_sub]; omega)
  have h₁ : 1 + (dist x y : ℝ) ≤ (1 + (radius (y-x) : ℝ))^2 := by
    nlinarith [sq_nonneg (radius (y-x):ℝ)]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow,Nat.cast_ofNat] at h₂
  refine (radial_upper hL hM w ht hw hm U hb A x y).trans ?_
  rw [Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos (by positivity),
    show 1/(128*(1+β*t)) = exponent t β / 2 by unfold exponent; field_simp; ring]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h₂ (exponent_pos ht hb).le])

theorem average_upper (hL : 3 ≤ L) (hM : 3 ≤ M) (w : Edge L M → ℝ)
    (ht : 0 ≤ t) (hw : ∀ e, |w e| ≤ t) (hm : m ≤ L*M) (U : ℝ) (hb : 0 ≤ β)
    (A : Edge L M → ℝ) (x : Site L M) (k : ℕ) :
    (∑ y, ‖G (grid w) m U β A x y‖) / ((L*M : ℕ) : ℝ) ≤
      (2 * (k : ℝ) + 1)^2 / ((L*M : ℕ) : ℝ) + (1 + (k : ℝ)) ^ (-exponent t β) := by
  let b := (1 + (k:ℝ)) ^ (-exponent t β)
  have hb' : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have h (y : Site L M) :
      ‖G (grid w) m U β A x y‖ ≤ (if (y-x) ∈ ball L M k then (1:ℝ) else 0) + b := by
    split
    · exact (G_le_one (grid w) (by rwa [card_site]) U β A x y).trans (le_add_of_nonneg_right hb')
    · next hn =>
      have hk : k ≤ radius (y-x) := by simp [ball] at hn; omega
      rw [zero_add]
      refine (radial_upper hL hM w ht hw hm U hb A x y).trans ?_
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
        (neg_nonpos.mpr (exponent_pos ht hb).le)
  have hs := (Equiv.subRight x).sum_comp
    (fun z => if z ∈ ball L M k then (1:ℝ) else 0)
  have hv : (0 : ℝ) < (L*M:ℕ) := by positivity
  rw [div_le_iff₀ hv,add_mul,div_mul_cancel₀ _ hv.ne']
  refine (sum_le_sum (fun y _ => h y)).trans ?_
  change (∑ y, ((if (Equiv.subRight x) y ∈ ball L M k then (1:ℝ) else 0) + b)) ≤ _
  rw [sum_add_distrib,hs,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_univ,card_site,mul_one,mul_comm _ b]
  exact add_le_add_left (by exact_mod_cast ball_card L M k) _

theorem no_condensation (ht : 0 ≤ t) (hb : 0 ≤ β) {ε : ℝ} (he : 0 < ε) :
    ∃ V₀ : ℕ, ∀ {L M : ℕ} [NeZero L] [NeZero M], 3 ≤ L → 3 ≤ M → V₀ ≤ L*M →
      ∀ w : Edge L M → ℝ, (∀ e, |w e| ≤ t) → ∀ m, m ≤ L*M → ∀ U : ℝ,
      ∀ A : Edge L M → ℝ, ∀ x : Site L M,
        (∑ y, ‖G (grid w) m U β A x y‖) / ((L*M : ℕ) : ℝ) < ε := by
  have htop : Tendsto (fun k : ℕ => 1 + (k : ℝ)) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,add_comm] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hp := (tendsto_rpow_neg_atTop (exponent_pos ht hb)).comp htop
  obtain ⟨k,hk⟩ := (hp.eventually (gt_mem_nhds (half_pos he))).exists
  have hv := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop ((2 * (k:ℝ) + 1)^2)
  obtain ⟨V₀,hV₀⟩ := eventually_atTop.1 (hv.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨V₀,?_⟩
  intro L M _ _ hL hM hV w hw m hm U A x
  exact (average_upper hL hM w ht hw hm U hb A x k).trans_lt
    ((add_lt_add (hV₀ (L*M) hV) hk).trans_eq (add_halves ε))

end Plane
end Exciton
