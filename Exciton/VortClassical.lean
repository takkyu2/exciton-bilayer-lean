module

public import Exciton.VortAction

/-! A standalone angle-integral stiffness theorem at fixed couplings for the square and cubic tori. -/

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

open Filter
variable {d k : ℝ} {K : ι → ℝ}

open Glaze
variable {α β γ : ℝ} {F : (Edge N → ℝ) → ℝ} {r₀ : ι → ℝ}

open MeasureTheory
variable {P : ι → ℕ} {ρ : ι → ℝ}

theorem CoolingData.fall (D : CoolingData K) (hd : 2 ≤ Fintype.card ι)
    (hb : broad N) (hw : regular N) (hF : LocalAction F)
    (hn : torque N P K ρ ≤ (1/4:ℝ)^2) :
    compactZ P K ρ F + compactZ P K (-ρ) F ≤
      (2-torque N P K ρ/8) * compactZ P K 0 F := by
  obtain ⟨k,hk⟩ := hF.bounded
  have hh := D.tuned.rough_fall hd D.ratios D.low hb hw
    (radian_periodic D.arcs hF.turns)
    (show 0 ≤ 65 * rowBill ι ι tolerance by
      have hp := tolerance_pos; unfold rowBill; positivity)
    (by norm_num : 0 < (1/10^6:ℝ)) (deep_fee D.room)
    (radian_rectangles _ hF.mixed tolerance_pos.le)
    (small_bill D.ratios.dim) (fun p => hk (radianMap N D.arcs p)) (radian_even _ hF.even)
    ((torque_norm D.root N P ρ).le.trans hn)
  simp only [compact_identity D.root,load_neg,load_zero]
  rwa [torque_norm D.root] at hh

def UniformFall (k : ℝ) :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι], 2 ≤ Fintype.card ι → Fintype.card ι ≤ 3 →
    ∀ (K : ι → ℝ), (∀ i, k ≤ K i) → (∀ i j, K i ≤ 40000000*K j) →
    ∀ (P N : ι → ℕ) [∀ i, NeZero (N i)] (l : ℕ) [NeZero l], (∀ i, N i = l) →
    ∀ (F : (Edge N → ℝ) → ℝ), LocalAction F → ∀ ρ : ι → ℝ, torque N P K ρ ≤ (1/4:ℝ)^2 →
      compactZ P K ρ F + compactZ P K (-ρ) F ≤
        (2-torque N P K ρ/8) * compactZ P K 0 F

theorem uniform_fall : ∃ k, 1 ≤ k ∧ UniformFall k := by
  obtain ⟨k,hk,hs⟩ := freezing
  refine ⟨k,hk,?_⟩
  intro ι _ _ hd hu K hK hr P N _ l _ he F hF ρ hn
  obtain ⟨D⟩ := hs hd hu K hK hr
  exact D.fall hd (broad_uniform hd l he) (regular_uniform hu he) hF hn

end Exciton.Boreas.Vortex
