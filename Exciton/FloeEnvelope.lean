module

public import Exciton.FloeSignal

/-! The lifted cosine correction and the clipped source interaction are bounded on the full real space. -/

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

theorem Arc.fee_bounded (q : Arc) : ∃ C, ∀ x, |q.fee x| ≤ C := by
  have hp : 0 < Solis.period q.scale := by linarith only [q.data.fine.period_two]
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=0+Solis.period q.scale)).exists_bound_of_continuousOn
    q.smooth.continuous.continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := q.data.mesh.periodic.exists_mem_Ico hp x 0
  rw [show q.fee x = q.fee y from he,← Real.norm_eq_abs]
  exact hC y (Set.Ico_subset_Icc_self hy)

theorem tame_fee (N : ι → ℕ) [∀ i, NeZero (N i)] (Q : ι → Arc) :
    Tame (feeOnWind (N:=N) Q) := by
  choose C hC using fun i => (Q i).fee_bounded
  refine ⟨(fee_smooth Q).continuous,∑ e : Edge N, C e.2,fun p => ?_⟩
  rw [fee_form]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e _ => hC e.2 _)

theorem Rectangles.minus {φ : Wind N → ℝ} (h : Rectangles φ c) :
    Rectangles (fun p => -φ p) c := by
  intro w hw x a b s t
  have he : corner (fun p => -φ p) x (s • a) (t • b) = -corner φ x (s • a) (t • b) := by
    unfold corner; ring
  rw [he,abs_neg]
  exact h w hw x a b s t

def jointFee (Q : ι → Arc) (G : ℂ → (Point N → ℝ) → ℝ) (p : Wind N) :=
  feeOnWind Q p - sourceMix G (signal N Q p)

def fixedFee (Q : ι → Arc) (G : ℂ → (Point N → ℝ) → ℝ) (x : ℝ) (p : Wind N) :=
  feeOnWind Q p - spread G x (radianMap N Q p)

namespace Layers
variable (h : Layers G c)
include h

theorem size (s : Point N → ℝ) (hs : ∀ i, |s i| ≤ 1/4) (A : Edge N → ℝ) :
    |∑ i, ∑ k ∈ range (last N+1), portion G (s i) i k A| ≤ sizeR N * (128*c*2) := by
  have := h.pos
  exact sum_control N _ _ (by positivity) (fun i k =>
    (h.pieces _ (hs i) i k).small (Trails.chart i k A))

theorem joint (hd : ∀ i, 10^21 ≤ (Q i).depth) :
    Tame (jointFee Q G) ∧ Rectangles (jointFee Q G) (1/64) := by
  have hr := local_rectangles h.sourceMix_bound whisper_pos.le (signal_sq Q) (signal_weight Q)
  have hf := fee_rectangles (N:=N) (by norm_num : 0 ≤ (1/10^6:ℝ)) (deep_fee hd)
  have ht : Rectangles (jointFee Q G) (1/64) := (hf.add hr.minus).mono (signal_bill h.dim)
  obtain ⟨b,hb⟩ := (tame_fee N Q).2
  have he (p : Wind N) : |jointFee Q G p| ≤ b + sizeR N * (128*c*2) :=
    (abs_sub ..).trans (add_le_add (hb p)
      (h.size _ (fun i => Saddle.clip_range (buttons (signal N Q p) i)) (wiring (signal N Q p))))
  exact ⟨⟨(ht.uniform (by norm_num) he).continuous,_,he⟩,ht⟩

end Layers

end Exciton.Boreas.Vortex
