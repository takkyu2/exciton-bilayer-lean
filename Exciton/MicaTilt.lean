module

public import Exciton.SleetFull

/-! A one-dimensional variance estimate from real two-sample comparison and integration by parts. -/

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


variable {b r h : ℝ → ℝ}

theorem duo_compensate (hb : StrictMono b) (hp : ∀ t, HasDerivAt b (h t) t)
    {j q : ℝ → ℝ} (hj : ∀ t, HasDerivAt j (r t) t) (hq : ∀ t, HasDerivAt q (p t) t)
    (hs : ∀ t u, 0 ≤ p t + 2*u*r t + u^2*h t) (s t : ℝ) :
    duo j j s t ≤ duo b q s t := by
  have go (s t : ℝ) (hst : s < t) : duo j j s t ≤ duo b q s t := by
    have hm (u : ℝ) : Monotone (fun x => q x + 2*u*j x + u^2*b x) := by
      have hd (x : ℝ) := ((hq x).fun_add ((hj x).const_mul (2*u))).fun_add
        ((hp x).const_mul (u^2))
      exact monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
        (fun x => by rw [(hd x).deriv]; exact hs x u)
    have hv := sub_pos.mpr (hb hst)
    have ht := hm (-(j t-j s)/(b t-b s)) hst.le
    field_simp at ht
    unfold duo
    apply le_of_mul_le_mul_left _ hv
    linarith only [ht]
  rcases lt_trichotomy s t with hl|rfl|hl
  · exact go s t hl
  · simp [duo]
  have h₀ := go t s hl
  rw [duo,duo] at h₀ ⊢
  linarith only [h₀]

theorem primitive_bounded {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {R : ℝ → V} (hc : Continuous R) (hk : 0 ≤ K) (hh : ∀ t, ‖R t‖ ≤ K) :
    ∃ P : ℝ → V, Slow P ∧ ∀ t, HasDerivAt P (R t) t := by
  let P (t : ℝ) := ∫ s in (0:ℝ)..t, R s
  have hd (t : ℝ) : HasDerivAt P (R t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ⟨P,⟨continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt,K,hk,fun t => ?_⟩,hd⟩
  have hm := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=P) (C:=K) (fun x _ => (hd x).differentiableAt)
    (fun x _ => by rw [(hd x).deriv]; exact hh x) (Set.mem_univ 0) (Set.mem_univ t)
  rw [show P 0 = 0 by simp [P],sub_zero,sub_zero,Real.norm_eq_abs] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (glass_abs t) hk)

theorem Tilt.brascamp (hb : Tilt p b) (ht : Tail p) (hg : Slow b) (hp : ∀ t, HasDerivAt b (h t) t)
    (hm : StrictMono b) {j q : ℝ → ℝ} (hj : Slow j) (hd : ∀ t, HasDerivAt j (r t) t)
    (hq : Continuous q) (hk : 0 ≤ K) (hh : ∀ t, ‖q t‖ ≤ K)
    (hs : ∀ t u, 0 ≤ q t + 2*u*r t + u^2*h t) :
    scatter p j j ≤ Expect p q := by
  obtain ⟨Q,hQ,hD⟩ := primitive_bounded hq hk hh
  rw [← hb.cov (ht.joint hg hQ) (ht.integrable (Slow.weak hq hh hk)) hD]
  exact hb.toLaw.compare (ht.joint hj hj) (ht.joint hg hQ) (duo_compensate hm hp hd hD hs)

end Exciton.Glaze
