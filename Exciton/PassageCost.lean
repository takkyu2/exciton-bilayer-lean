module

public import Exciton.PassageRelative

/-! Volume-independent cost per contact or excited island in the thermal expansion. -/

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
variable {k : ℕ} {A : Mat (Fock Z)} {u : ℝ}

def unitCost (d k : ℕ) (b γ x : ℝ) :=
  d * (bondCost d b γ x + edgePrice d k b γ x)

def expansionCost (d k : ℕ) (b γ x : ℝ) :=
  (4:ℝ)^k * Real.exp (unitCost d k b γ x)

theorem expansion_one (d k : ℕ) (b x : ℝ) (hg : 0 < γ) :
    1 ≤ expansionCost d k b γ x := by
  refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (Real.one_le_exp ?_)
  unfold unitCost bondCost edgePrice
  positivity

omit [Fintype T] in
theorem region_le (hG : G.Degree d) (hg : 0 < γ) (hu : 0 ≤ u) (hx : u ≤ x)
    (s : Finset T) (F : Finset ι) (b : ℝ) (k : ℕ) :
    regionCost s G F d k b γ u ≤ s.card * unitCost d k b γ x := by
  have hi : ((within G s \ F).card:ℝ) ≤ s.card*(d:ℝ) := by
    exact_mod_cast (card_le_card (show within G s \ F ⊆ incident G s from sdiff_subset.trans (within_incident G s))).trans
      (incident_count hG s)
  have hj : ((rim G s).card:ℝ) ≤ s.card*(d:ℝ) := by
    exact_mod_cast (card_le_card (show rim G s ⊆ incident G s from sdiff_subset)).trans
      (incident_count hG s)
  rw [unitCost,← mul_assoc,mul_add]
  unfold regionCost bondCost edgePrice
  rw [abs_of_nonneg hu,abs_of_nonneg (hu.trans hx)]
  gcongr

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem marks_size (G : Links T ι) (F : Finset ι) (r : Finset T) :
    (footprint G F ∪ r).card ≤ 2 * (F.card+r.card) := by
  have hf : (footprint G F).card ≤ 2*F.card := by
    refine (card_biUnion_le ..).trans ?_
    simp [Links.ends,G.proper,mul_comm]
  exact (card_union_le _ _).trans (by omega)

theorem exchange_cost (hr : Routed D.label G g α) (hG : G.Degree d) (hg : 0 < γ)
    (hu : 0 ≤ u) (hx : u ≤ x) (hk : ∀ a, Fintype.card (D.piece a).X ≤ k)
    (s : Finset T) (F : Finset ι) (b : ℝ) (θ : R → ℝ) :
    D.exteriorExchange G (bundle α g θ) s u * Real.exp (regionCost s G F d k b γ u) ≤
      (expansionCost d k b γ x)^s.card * D.exchangeWeight G (bundle α g θ) u := by
  have hn : 0 ≤ D.exchangeWeight G (bundle α g θ) u :=
    D.background_nonneg univ (D.gain_adj G (bundle_adj α g θ) _ _)
  refine (mul_le_mul_of_nonneg_right (D.exterior_le hr θ hu hk s) (Real.exp_pos _).le).trans ?_
  rw [expansionCost,mul_pow,← Real.exp_nat_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (region_le hG hg hu hx s F b k)) (by positivity)) hn

theorem uniform_mark (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hβ : 0 ≤ β) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x ε) (hr' : Real.exp (-(β*γ)) ≤ ε)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k)
    (hs : footprint G F ⊆ s) (hR : r ⊆ s)
    (hn : Based D.label s N) (ha : Based D.label sᶜ A) (hA : ‖A‖ ≤ 1) :
    ‖D.markedSample G (bundle α g θ) β t F r
      (D.gain G (bundle α g θ) (β*t^2) Fᶜ) (N*A)‖ ≤
      ε^(F.card+r.card) * ‖N‖ * ((expansionCost d k b γ x)^s.card *
        D.exchangeWeight G (bundle α g θ) (β*t^2)) := by
  refine (D.localized_exchange hr hθ hG hg hb hv hβ he hx ht hr' hk hs hR hn ha hA).trans ?_
  rw [mul_assoc (ε^_ * ‖N‖)]
  exact mul_le_mul_of_nonneg_left
    (D.exchange_cost hr hG hg.1 (by positivity) hx hk s F b θ) (by positivity)

end Embed.Layout

end Exciton
