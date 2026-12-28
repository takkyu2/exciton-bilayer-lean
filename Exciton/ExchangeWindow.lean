module

public import Exciton.LocalPrice

/-! All local price estimates hold up to a fixed strictly positive value of βt². -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {g' : Net Z R} {b' : ℝ} {V' : ι → Mat (Fock Z)}

def Brief (p K d : ℕ) (γ b x t β : ℝ) :=
  0 < β ∧ |t| ≤ weakRadius p K γ b d ∧ winter p K γ ≤ β ∧
  β*toll γ (strength γ b d) t ≤ 1 ∧
  ∃ u C : ℝ, 0 < u ∧ Small γ ((1+2*u)*b) C t d ∧ β*toll γ C t ≤ 1 ∧
    u*x = 9 * limitFactor p K

theorem choose_brief (p K d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (hx : 0 < x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t β : ℝ, |t| ≤ ε → 0 < β → winter p K γ ≤ β → β*t^2 ≤ ε →
      Brief p K d γ b x t β := by
  let u := 9 * limitFactor p K / x
  let B := (1+2*u)*b
  let C := strength γ B d
  have hl := limitFactor_pos p K
  have hu : 0 < u := by unfold u; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  let price := fun c : ℝ => 1 / (γ/2*c^2+1)
  have hp (c) : 0 < price c := by unfold price; positivity
  refine ⟨min (min (weakRadius p K γ b d) (weakRadius p K γ B d))
      (min (price (strength γ b d)) (price C)),
    lt_min (lt_min (weakRadius_pos _ _ hg hb _) (weakRadius_pos _ _ hg hB _)) (lt_min (hp _) (hp _)),?_⟩
  intro t β ht hβ hc he
  have cost (c) (hw : β*t^2 ≤ price c) : β*toll γ c t ≤ 1 := by
    unfold price at hw
    rw [le_div_iff₀ (by positivity)] at hw
    unfold toll
    linarith [show 0 ≤ β*t^2 by positivity]
  have ht' := le_of_le_min_left ht
  have he' := le_of_le_min_right he
  exact ⟨hβ,le_of_le_min_left ht',hc,cost _ (le_of_le_min_left he'),u,C,hu,
    (count_window hg hB (le_of_le_min_right ht') hc).1,cost _ (le_of_le_min_right he'),
    div_mul_cancel₀ _ hx.ne'⟩

theorem small_change [Nonempty T] (hr : Routed D.label G g α) (hr' : Routed D.label G g' α)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hw' : Bound α g' b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (he : Brief p K d γ b x t β)
    (hm : D.margin m p) (hx : ∀ i ∉ incident G {a}, bundle α g' 0 i = bundle α g 0 i) :
    Exciton.Z (D.assemble g' t) m U β 0 0 ≤ Real.exp x * Exciton.Z (D.assemble g t) m U β 0 0 := by
  obtain ⟨hβ,ht,hc,h₁,_,_,hu,h,h₂,hprice⟩ := he
  exact D.compare_contacts hr hr' hd hb hw hw' hg hK hβ ht hc hm hu h h₁ h₂ hx hprice

end Layout


end Embed

end Exciton
