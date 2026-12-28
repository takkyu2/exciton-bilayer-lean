module

public import Exciton.VortExpand

/-! Centered partition function estimate for the compact cosine action with a periodic perturbation. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Solis
variable {D R Λ : ℝ} {A : ι → ℝ}

variable {Q : ι → Arc} {B : ℕ} {α : ℝ} {φ : Wind N → ℝ} {p : Wind N}

open Glaze
variable {y₀ : Point N → ι → ℝ} {u : Lines N × Coloring N (Tones Q)}

variable {W : (Point N → ι → ℝ) → ℝ} {c : ι → ℝ}

open MeasureTheory

def angleMap (Q : ι → Arc) (c : ι → ℝ) (t : Pinned N ℝ) :=
  fun x i => c i + Solis.period (Q i).scale * delta (extend t) i x

def angleMass (Q : ι → Arc) (W : (Point N → ι → ℝ) → ℝ) (c : ι → ℝ) :=
  ∫ t in cube (Free N), angleFactor Q W (angleMap Q c t)

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem extend_cont (x : Point N) : Continuous (fun t : Pinned N ℝ => extend t x) := by
  by_cases hx : x = 0
  · simp [hx,continuous_const]
  simp only [extend,dite_eq_left hx]
  exact continuous_apply _

omit [∀ i, NeZero (N i)] in
theorem angle_cont (Q : ι → Arc) (c : ι → ℝ) :
    Continuous (angleMap (N:=N) Q c) := by
  refine continuous_pi fun x => continuous_pi fun i => continuous_const.add
    (continuous_const.mul ((extend_cont _).sub (extend_cont _)))

theorem factor_cont (Q : ι → Arc) (hw : Continuous W) :
    Continuous (angleFactor Q W) := by
  unfold angleFactor arcCost Solis.cost Solis.density
  fun_prop

omit [∀ i, NeZero (N i)] in
theorem Tuning.angles (h : Tuning Q A D R Λ) (c : ι → ℝ) (t : Pinned N ℝ) :
    flat N c + pinnedMap N A Λ t = overlay (angleMap Q c t) := by
  rw [pinnedMap_apply]
  apply wind_ext
  rintro (i|i|i) x <;> simp [flat,lift,overlay,angleMap,h.step]

theorem Tuning.for_angles (h : Tuning Q A D R Λ) (hr : repeats Q W) (hw : Continuous W)
    (c : ι → ℝ) :
    h.ink.edgeSum A Λ (liftedFee Q W) (flat N c) (angleFactor Q W ∘ angleMap Q c) := by
  refine ⟨(factor_cont _ hw).comp (angle_cont _ _),fun t => ?_⟩
  refine (h.expand hr (angleMap Q c t)).congr_fun fun u => ?_
  rw [Ink.edgeTest,add_assoc,h.angles]

theorem Tuning.cosine_fall (h : Tuning Q A D R Λ)
    (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (hr : repeats Q W) (hW : Continuous W)
    (hφ : MildField (liftedFee Q W) α) (he : α ≤ 1/64)
    (hev : ∀ w, liftedFee Q W (-w) = liftedFee Q W w)
    (hn : (Fintype.card (Point N):ℝ) * (∑ i, (c i)^2) ≤ (1/4:ℝ)^2) :
    angleMass Q W c + angleMass Q W (-c) ≤
      (2-(Fintype.card (Point N):ℝ) * (∑ i, (c i)^2)/8) * angleMass Q W 0 := by
  have h₀ := h.for_angles hr hW 0
  have h₂ := h.for_angles hr hW (-c)
  rw [flat_zero] at h₀
  have hn' : ‖whole A N (flat N c)‖ ≤ 1/4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rwa [flat_whole,flat_norm]
  have hf : flat N (-c) = -flat N c := by
    apply wind_ext
    rintro (i|i) x <;> simp [col,flat,pack]
  rw [hf] at h₂
  have ht := h.ink.angle_fall hd ha hc hb hw hφ he hev (fun _ _ => flat_closed ..) hn'
    h₀ (h.for_angles hr hW c) h₂
  rw [flat_whole,flat_norm] at ht
  exact ht

end Exciton.Boreas.Vortex
