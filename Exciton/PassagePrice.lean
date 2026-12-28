module

public import Exciton.PassageReturn

/-! The sum over the crossing clocks costs only the weighted boundary size. -/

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

omit [DecidableEq E] in
theorem passage_sum {f g : Finset (Beats E n) → ℂ} {X : ℝ} (c : E → ℂ)
    (hn : 0 < n) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hf : ∀ S, ‖f S‖ ≤ X * ∏ a ∈ S, p a.2)
    (hg : ∀ S, ‖g S‖ ≤ C * ∏ a ∈ S, q a.2) :
    ‖∑ S, Clockwork.bill c S * (f S * g S)‖ ≤
      X * C * Real.exp (∑ i, ‖c i‖ * p i * q i) := by
  have hx : 0 ≤ X := by simpa using (norm_nonneg _).trans (hf ∅)
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg ∅)
  let v (a : Beats E n) := ‖factorAt c n a‖ * p a.2 * q a.2
  have hv (a : Beats E n) : 0 ≤ v a :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (hp _)) (hq _)
  have he : ∑ a, v a = ∑ i, ‖c i‖ * p i * q i := by
    have h' (a : Beats E n) : v a = dt n * (‖c a.2‖ * p a.2 * q a.2) := by
      unfold v
      rw [factorAt,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ dt n by unfold dt; positivity)]
      ring
    simp only [h',Fintype.sum_prod_type,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc,dt,inv_mul_cancel₀ (by positivity),one_mul]
  rw [← he,Real.exp_sum]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (f:=fun a => 1+v a) (fun a _ => add_nonneg zero_le_one (hv a))
      (fun a _ => by rw [add_comm]; exact Real.add_one_le_exp (v a))) (mul_nonneg hx hc)))
  rw [prod_one_add,powerset_univ,mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [norm_mul,norm_mul,Clockwork.bill,norm_prod]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (hf S) (hg S) (norm_nonneg _)
    ((norm_nonneg _).trans (hf S))) (prod_nonneg fun _ _ => norm_nonneg _)).trans_eq ?_
  simp only [v,prod_mul_distrib]
  ring

/-- Only boundary histories enter the exterior comparison, including all exterior exchanges in K. -/
def ExteriorBound (L : List E) (W : E → Mat (Fock Z)) (K A : Mat (Fock Z))
    (C : ℝ) (q : E → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Beats E n),
    ‖side L S W K A‖ ≤ C * ∏ a ∈ S, q a.2

theorem passage_estimate [Nonempty E] (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hβ : 0 ≤ β) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x ε) (hr' : Real.exp (-(β*γ)) ≤ ε)
    (hs : footprint G F ⊆ s) (hR : r ⊆ s) (hm : Based D.label s M)
    (hm' : Overlay D.label d M R₀) (hn : Based D.label s N)
    (hk : Based D.label sᶜ K) (ha : Based D.label sᶜ A)
    (hy : ∀ i, Based D.label s (Y i)) (hw : ∀ i, Based D.label sᶜ (W i))
    (hL : Whole L) (hY : ∀ i, Priced D.label d (Y i) (p i)) (hq : ∀ i, 0 ≤ q i)
    (hW : ExteriorBound L W K (A * D.force sᶜ) C q) (c : E → ℂ) :
    ‖D.markedSample G (bundle α g θ) β t F r
        (M + K + ∑ i, c i • (Y i * W i)) (N*A)‖ ≤
      ε^(F.card+r.card) * (‖N‖ * Real.exp R₀) * C *
        Real.exp (∑ i, ‖c i‖ * p i * q i) := by
  apply le_of_tendsto (D.excursions_limit hr hθ hs hR hm hn hk ha hy hw hL c β t).norm
  filter_upwards [eventually_gt_atTop 0,hW] with n hn' hW'
  refine passage_sum c hn' (fun i => (hY i).nonneg) hq ?_ hW'
  intro S
  exact (D.inner_estimate hr θ hG hg hb hv hβ hm' he hx ht hr' hY hL hn' S N s F r).trans_eq
    (by ring)

end Embed.Layout

end Exciton
