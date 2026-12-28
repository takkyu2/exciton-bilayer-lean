module

public import Exciton.FloeEnvelope

/-! Uniform continuity for a maximum of bounded potentials with a common rectangle bound. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Real Glaze Knots Torus.Trails
variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η u v : ℝ} {i₀ j₀ : Point N} {k : ℕ}
    {e f : Edge N} {A : Edge N → ℝ} {Q : ι → Arc} {p : Wind N}

variable {I : Type} {φ : Wind N → ℝ} {Φ : I → Wind N → ℝ} {M : ℝ}

theorem max_tame (h : ∀ i, Rectangles (Φ i) (1/64))
    (hb : ∀ i p, |Φ i p| ≤ M) (he : ∀ p, ∃ i, φ p = Φ i p)
    (hu : ∀ p i, Φ i p ≤ φ p) : Tame φ := by
  have hb' (p : Wind N) : |φ p| ≤ M := by
    obtain ⟨i,hi⟩ := he p
    rw [hi]; exact hb i p
  refine ⟨UniformContinuous.continuous ?_,M,hb'⟩
  have hM := (abs_nonneg _).trans (hb' 0)
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let δ := min 1 (ε/(2*M+2))
  have hr (x y : Wind N) (hxy : dist x y < δ) : φ x-φ y < ε := by
    by_cases h₀ : x = y
    · simpa [h₀] using hε
    obtain ⟨i,hi⟩ := he x
    unfold δ at hxy
    rw [lt_min_iff,dist_eq_norm] at hxy
    have hp := norm_sub_pos_iff.mpr h₀
    have hh := Glide.increment_scaled hp.le hxy.1.le hM
      (by positivity : 0 ≤ (1/64)*‖x-y‖^2) (hb i) (fun t => (h i).quadratic t (x-y)) y
    rw [add_sub_cancel] at hh
    have ht := (lt_div_iff₀ (by positivity : 0 < 2*M+2)).mp hxy.2
    rw [hi]
    refine lt_of_le_of_lt (sub_le_sub_left (hu y i) _) ?_
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hh,mul_lt_mul_of_pos_left ht hp,
      mul_le_mul_of_nonneg_left (le_abs_self (Φ i x-Φ i y)) hp.le,sq_nonneg ‖x-y‖]
  refine ⟨δ,by unfold δ; positivity,fun x y hxy => ?_⟩
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hr y x ((dist_comm y x).trans_lt hxy)],hr x y hxy⟩

namespace Layers
variable (h : Layers G c)
include h

theorem fixed (hd : ∀ i, 10^21 ≤ (Q i).depth) (hx : |ξ| ≤ 1/4) :
    Rectangles (fixedFee Q G ξ) (1/64) := by
  have h₀ : FlatBound (spread G ξ) (rawMatrix N ι whisper) := by
    have hh : ∀ x, |x| ≤ 1/4 → ∀ i k,
        SmallPiece distance i k (128*c) (withLayer G distance i (pre (Point N) i) k x) :=
      h.pieces
    have hc := h.pos
    have hf (i : Point N) (k : ℕ) :
        FlatBound (portion G ξ i k) (Trails.budget (128*c) i k) :=
      transfer_flat (by positivity) (hh _ hx _ _)
    have hg (i : Point N) := FlatBound.sum (range (last N+1)) (hf i)
    exact (((FlatBound.sum univ hg).bound (sum_budget (by positivity) _)).bound
      h.toll_le).const_add _
  have hu : FlatBound (spread G ξ) (rawMatrix N ι tolerance) :=
    h₀.bound fun i j => mul_le_mul_of_nonneg_right (by norm_num [whisper,tolerance]) (fall_nn ..)
  have hr := radian_rectangles Q hu tolerance_pos.le
  have hf := fee_rectangles (N:=N) (by norm_num : 0 ≤ (1/10^6:ℝ)) (deep_fee hd)
  exact (hf.add hr.minus).mono (small_bill h.dim)

end Layers

end Exciton.Boreas.Vortex
