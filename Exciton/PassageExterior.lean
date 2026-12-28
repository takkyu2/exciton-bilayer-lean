module

public import Exciton.PassageGibbs

/-! The exact partition on the untouched islands controls all time-ordered exterior insertions. -/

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
open Clockwork Coupled Passage Filter Topology
variable {E : Type} [Fintype E] [DecidableEq E] {L : List E}
    {Y W : E → Mat (Fock Z)} {c : E → ℂ} {K A : Mat (Fock Z)} {n : ℕ}
    {p q : E → ℝ}

/-- Normalized by the dimension of the original Fock space. The projection is inside the trace. -/
def background (s : Finset T) (K : Mat (Fock Z)) :=
  (D.force s * exp K).trace.re / Fintype.card (Fock Z)

omit [Fintype T] in
theorem background_price [Nonempty E] (hk : K.IsHermitian) (hc : Commute (D.force s) K)
    (ha : ‖A‖ ≤ 1) (hw : ∀ i, ‖W i‖ ≤ 1) (hf : ∀ i, Commute (D.force s) (W i))
    (hL : Whole L) :
    ExteriorBound L W K (A * D.force s) (D.background s K) (fun _ => 1) := by
  filter_upwards [eventually_gt_atTop 0] with n hn S
  have hu (a : Beats E n) : Commute (D.force s) (recorded S W a) := by
    unfold recorded pick
    split
    · exact hf _
    exact Commute.one_right _
  have hv (a : Beats E n) : ‖recorded S W a‖ ≤ 1 := by
    unfold recorded pick
    split
    · exact hw _
    simp
  have ht : ((rounds L n).length:ℝ) * stride E n = 1 := by
    have h : (0:ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
    rw [(rounds_full hL n).size,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,stride,dt]
    field_simp
  rw [Passage.side,meanTrace,norm_div,Complex.norm_natCast,prod_const_one,mul_one,background]
  exact div_le_div_of_nonneg_right (chain_trace hk (D.force_cut s) hc hu ha hv ht)
    (Nat.cast_nonneg _)

theorem boundary_reduction [Nonempty E] (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hβ : 0 ≤ β) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x ε) (hr' : Real.exp (-(β*γ)) ≤ ε)
    (hs : footprint G F ⊆ s) (hR : r ⊆ s) (hm : Based D.label s M)
    (hm' : Overlay D.label d M R₀) (hn : Based D.label s N)
    (hk : Based D.label sᶜ K) (ha : Based D.label sᶜ A)
    (hy : ∀ i, Based D.label s (Y i)) (hw : ∀ i, Based D.label sᶜ (W i))
    (hL : Whole L) (hY : ∀ i, Priced D.label d (Y i) (p i))
    (hK : K.IsHermitian) (hc : Commute (D.force sᶜ) K) (hA : ‖A‖ ≤ 1)
    (hW : ∀ i, ‖W i‖ ≤ 1) (hf : ∀ i, Commute (D.force sᶜ) (W i)) (c : E → ℂ) :
    ‖D.markedSample G (bundle α g θ) β t F r
        (M + K + ∑ i, c i • (Y i * W i)) (N*A)‖ ≤
      ε^(F.card+r.card) * (‖N‖ * Real.exp R₀) * D.background sᶜ K *
        Real.exp (∑ i, ‖c i‖ * p i) := by
  have hu := D.background_price hK hc hA hW hf hL
  simpa only [mul_one] using D.passage_estimate hr hθ hG hg hb hv hβ he hx ht hr' hs hR hm hm'
    hn hk ha hy hw hL hY (fun _ => zero_le_one) hu c

end Embed.Layout

end Exciton
