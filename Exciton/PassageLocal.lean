module

public import Exciton.PassageRim

/-! Resum the exchange away from the marks before applying any absolute estimate. -/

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
variable {k : ℕ} {A K : Mat (Fock Z)}

omit [Fintype T] in
theorem background_nonneg (s : Finset T) (h : K.IsHermitian) : 0 ≤ D.background s K := by
  rw [background,Matrix.trace_mul_comm]
  exact div_nonneg (mass_ge (D.force_cut s) h) (Nat.cast_nonneg _)

theorem across_estimate (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hβ : 0 ≤ β) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x ε) (hr' : Real.exp (-(β*γ)) ≤ ε)
    (hs : footprint G F ⊆ s) (hR : r ⊆ s) (hm : Based D.label s M)
    (hm' : Overlay D.label d M R₀) (hn : Based D.label s N)
    (hk : Based D.label sᶜ K) (ha : Based D.label sᶜ A)
    (hK : K.IsHermitian) (hc : Commute (D.force sᶜ) K) (hA : ‖A‖ ≤ 1)
    {B : Mat (Fock Z)} (hB : D.CrossingSum s d B C) :
    ‖D.markedSample G (bundle α g θ) β t F r (M + K + B) (N*A)‖ ≤
      ε^(F.card+r.card) * ‖N‖ * D.background sᶜ K * Real.exp (R₀+C) := by
  classical
  obtain ⟨E,ie,ne,Y,W,c,hy,rfl,hu⟩ := hB
  have hL : Whole (univ : Finset E).toList := ⟨nodup_toList _,by simp⟩
  have hh := D.boundary_reduction hr hθ hG hg hb hv hβ he hx ht hr' hs hR hm hm' hn hk ha
    (fun i => (hy i).1) (fun i => (hy i).2.2.1) hL (p:=fun _ => Real.exp (2*d))
    (fun i => (hy i).2.1) hK hc hA (fun i => (hy i).2.2.2.1) (fun i => (hy i).2.2.2.2) c
  have hpos := D.background_nonneg sᶜ hK
  refine hh.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu)
    (by positivity)).trans_eq ?_)
  rw [Real.exp_add]
  ring

def exteriorExchange (G : Links T ι) (V : ι → Mat (Fock Z)) (s : Finset T) (x : ℝ) :=
  D.background sᶜ (D.gain G V x (within G sᶜ))

def regionCost (s : Finset T) (G : Links T ι) (F : Finset ι) (d k : ℕ) (b γ x : ℝ) :=
  (within G s \ F).card * bondCost d b γ x + (rim G s).card * edgePrice d k b γ x

theorem localized_exchange (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hβ : 0 ≤ β) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x ε) (hr' : Real.exp (-(β*γ)) ≤ ε)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k)
    (hs : footprint G F ⊆ s) (hR : r ⊆ s)
    (hn : Based D.label s N) (ha : Based D.label sᶜ A) (hA : ‖A‖ ≤ 1) :
    ‖D.markedSample G (bundle α g θ) β t F r
      (D.gain G (bundle α g θ) (β*t^2) Fᶜ) (N*A)‖ ≤
      ε^(F.card+r.card) * ‖N‖ * D.exteriorExchange G (bundle α g θ) s (β*t^2) *
        Real.exp (regionCost s G F d k b γ (β*t^2)) := by
  have hm : footprint G (within G s \ F) ⊆ s := by
    intro a he
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2 h
  rw [D.gain_regions hs]
  exact D.across_estimate hr hθ hG hg hb hv hβ he hx ht hr' hs hR
    (D.gain_based hr hθ hm _) (D.gain_price hr hθ hg hv _ _ _) hn
    (D.gain_based hr hθ (within_inside G sᶜ) _) ha
    (D.gain_adj G (bundle_adj α g θ) _ _)
    (D.force_comm fun a _ => (D.gain_comm hr θ _ _ a).symm).symm hA
    (D.crossing_price hr hθ hg hv hk s _ d)

end Embed.Layout

end Exciton
