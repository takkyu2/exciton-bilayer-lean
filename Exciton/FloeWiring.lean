module

public import Exciton.FloeRows

/-! Joint bond and source coordinates, with one real source at each site. -/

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

abbrev Leads (N : ι → ℕ) := Point N × Option ι

def wiring (r : Leads N → ℝ) (e : Edge N) := r (e.1,some e.2)

def buttons (r : Leads N → ℝ) (i : Point N) := r (i,none)

def sourceMix (G : ℂ → (Point N → ℝ) → ℝ) (r : Leads N → ℝ) :=
  ∑ i, layerSum G i (wiring r) (buttons r i)

variable {r₀ : Leads N → ℝ}

omit [∀ i, NeZero (N i)] in
theorem wire_edges (r : Leads N → ℝ) (i : Point N) (a : ι) (u : ℝ) :
    wiring (r+Pi.single (i,some a) u) = wiring r + Pi.single (i,a) u ∧
      buttons (r+Pi.single (i,some a) u) = buttons r := by
  constructor
  · funext ⟨j,b⟩
    simp [wiring,Pi.single_apply]
  funext j
  simp [buttons]

omit [∀ i, NeZero (N i)] in
theorem wire_sources (r : Leads N → ℝ) (i : Point N) (u : ℝ) :
    wiring (r+Pi.single (i,none) u) = wiring r ∧
      buttons (r+Pi.single (i,none) u) = buttons r + Pi.single i u := by
  constructor
  · funext e
    simp [wiring]
  funext j
  simp [buttons,Pi.single_apply]

theorem source_incr (G : ℂ → (Point N → ℝ) → ℝ) (r : Leads N → ℝ) (i : Point N) (u : ℝ) :
    Knots.diff (sourceMix G) r (Pi.single (i,none) u) =
      layerSum G i (wiring r) (buttons r i+u) - layerSum G i (wiring r) (buttons r i) := by
  rw [Knots.diff,sourceMix,sourceMix,(wire_sources ..).1,(wire_sources ..).2]
  exact sum_entry (fun j => layerSum G j (wiring r)) i (buttons r) u

namespace Layers
variable (h : Layers G c)
include h

theorem bonds (t : Point N → ℝ) :
    FlatBound (fun A => ∑ i, layerSum G i A (t i)) (rawMatrix N ι whisper) := by
  have hc : 0 ≤ 128*c := by have := h.pos; positivity
  have hf (i : Point N) (k : ℕ) :
      FlatBound (fun A => oneLayer G i k A (t i)) (Trails.budget (128*c) i k) :=
    transfer_flat hc (h.pieces _ (Saddle.clip_range _) _ _)
  have hg (i : Point N) := FlatBound.sum (range (last N+1)) (hf i)
  exact ((FlatBound.sum univ hg).bound (sum_budget hc _)).bound h.toll_le

theorem sourceMix_bound : FlatBound (sourceMix G) (rawMatrix N (Option ι) whisper) := by
  rintro r ⟨i,_|a⟩ ⟨j,_|b⟩ u v hu hv
  · rw [source_incr,source_incr,(wire_sources ..).1,(wire_sources ..).2,Pi.add_apply]
    by_cases hij : i = j
    · subst j
      rw [Pi.single_eq_same,rawMatrix,Trails.fall,distance_same,pow_zero,mul_one]
      exact h.one_center i (wiring r) (buttons r i) u v
    rw [Pi.single_eq_of_ne hij,add_zero,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg whisper_pos.le (fall_nn ..)) (abs_nonneg _))
      (abs_nonneg _)
  · rw [source_incr,source_incr,(wire_edges ..).1,(wire_edges ..).2]
    rw [rawMatrix,fall_rev,mul_right_comm]
    exact h.meet i (j,b) (wiring r) (buttons r i) v u
  · rw [Knots.diff_swap,source_incr,source_incr,(wire_edges ..).1,(wire_edges ..).2]
    exact h.meet j (i,a) (wiring r) (buttons r j) u v
  have he := h.bonds (buttons r) (wiring r) (i,a) (j,b) u v hu hv
  simp only [Knots.diff,sourceMix,(wire_edges ..).1,(wire_edges ..).2]
  exact he

end Layers

end Exciton.Boreas.Vortex
