module

public import Exciton.EncloseKeep

/-! Local bound at the original two charges with the penalized exterior resummed. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)

open Defect Coupled
variable {m k : ℕ} {ν : ℝ} {A : Mat (Fock Z)}

def dampedOutside (G : Links T ι) (V : ι → Mat (Fock Z)) (x : ℝ)
    (s : Finset T) (m k : ℕ) (ν : ℝ) :=
  D.gain G V x (within G sᶜ) + D.flatWall s m k ν

omit [DecidableEq ι] in
theorem damped_adj (G : Links T ι) (hv : ∀ i, (V i).IsHermitian)
    (x : ℝ) (s : Finset T) (m k : ℕ) (ν : ℝ) :
    (D.dampedOutside G V x s m k ν).IsHermitian :=
  (D.gain_adj G hv x _).add (levels_adj _)

theorem canonical_rim (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hβ : 0 ≤ β) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x ε) (hr' : Real.exp (-(β*γ)) ≤ ε)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hν : 0 ≤ ν)
    (hs : footprint G F ⊆ s) (hR : r ⊆ s)
    (hn : Based D.label s N) (ha : Based D.label sᶜ A) (hA : ‖A‖ ≤ 1) (m : ℕ) :
    ‖D.markedSample G (bundle α g θ) β t F r
      (D.gain G (bundle α g θ) (β*t^2) Fᶜ) (N*A*sectionAt Z m m)‖ ≤
      ε^(F.card+r.card) * ‖N‖ *
        D.background sᶜ (D.dampedOutside G (bundle α g θ) (β*t^2) s m k ν) *
        Real.exp (regionCost s G F d k b γ (β*t^2)) := by
  have hm : footprint G (within G s \ F) ⊆ s := by
    intro a he
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2 h
  have hK := D.damped_adj G (bundle_adj α g θ) (β*t^2) s m k ν
  have hp := D.background_nonneg sᶜ hK
  rw [D.canonical_wall G (keep_bundle m α g θ) hk hν β t s]
  refine D.canonical_local (D.markMap G _ β t F r _) hn ha hA ?_ m
  intro N' A' hn' ha' hl hA'
  change ‖D.markedSample G _ β t F r _ (N'*A')‖ ≤ _
  rw [D.gain_regions hs,add_right_comm,add_assoc _ _ (D.flatWall s m k ν)]
  have hh := D.across_estimate hr hθ hG hg hb hv hβ he hx ht hr' hs hR
    (D.gain_based hr hθ hm (β*t^2)) (D.gain_price hr hθ hg hv _ _ d) hn'
    ((D.gain_based hr hθ (within_inside G sᶜ) _).plus (D.outside_based s _)) ha'
    hK ((D.force_comm fun a _ => (D.gain_comm hr θ _ _ a).symm).symm.add_right
      (D.outside_force_comm s _ _)) hA' (D.crossing_price hr hθ hg hv hk s (β*t^2) d)
  refine hh.trans ?_
  unfold regionCost
  gcongr
  exact le_rfl

end Embed.Layout

end Exciton
