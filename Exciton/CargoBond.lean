module

public import Exciton.CargoUnit

/-! Each removed or replaced exchange costs a constant independent of the two volumes. -/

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
open Defect Coupled Desk
open scoped Kronecker
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {e : Y ≃ D.Config} {H K : Mat D.Config} {A B : Mat (Fock Z)}
    {J L : Mat (Fock Z × Y)}
variable {k : ℕ} {a c : T} {z w : ℂ} {ι' : Type} {H' : ι' → Mat (Fock Z)}

def bondBudget (d k : ℕ) (b γ : ℝ) :=
  ((k:ℝ)+1)^4 * ((b^2/γ) * (Real.exp (2*d) * Real.exp (2*d)))

variable [Nonempty Y]

omit [Fintype ι] in
theorem bond_budget (e : Y ≃ D.Config) (hr : Routed D.label G g α)
    (hθ : D.Phases G g α θ δ ϕ) (hg : D.uniform γ) (hv : Bound α g b)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (s : Finset T) (i : ι) (d : ℕ) :
    Dressed D.label d H' 0 (bondBudget d k b γ)
      (fun _ => D.mixedBond e s G g α δ ϕ i) := by
  let I := D.Spin (G.l i) × D.Spin (G.r i)
  let A := D.spinMatrix G g α i (δ i) (ϕ i)
  let c := b^2/γ * (Real.exp (2*d) * Real.exp (2*d))
  have hn : ‖D.joinOp (G.l i) (G.r i) A‖ ≤ b^2/γ := by
    rw [show A = D.spinMatrix G g α i (δ i) (ϕ i) from rfl,
      ← D.site_form hr (hθ.color i) (hθ.phase i)]
    exact D.second_norm G hg (bundle_norm hv θ i)
  unfold mixedBond mixedPair
  refine Dressed.raise (p:=∑ _ : I, ∑ _ : I, c)
    (Dressed.sum _ fun l _ => Dressed.sum _ fun j _ => ?_) ?_
  · have hm := (D.mixed_price (H':=H') e s (G.l i) l.1 j.1 d).times_zero
      (D.mixed_price e s (G.r i) l.2 j.2 d)
    exact (hm.coeff (A l j)).raise (mul_le_mul_of_nonneg_right
      ((D.join_entry (G.proper i) A l j).trans hn) (by positivity))
  have hc : 0 ≤ c := by have := hg.1; unfold c; positivity
  have hI : (Fintype.card I:ℝ) ≤ ((k:ℝ)+1)^2 := by
    unfold I
    rw [Fintype.card_prod,pow_two,Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast D.spin_cap (hk (G.l i)))
      (by exact_mod_cast D.spin_cap (hk (G.r i))) (by positivity) (by positivity)
  simp only [sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hI hI (by positivity) (by positivity)) hc).trans_eq ?_
  unfold bondBudget c
  ring

omit [Fintype ι] in
theorem change_budget (e : Y ≃ D.Config) (hr : Routed D.label G g α)
    (hθ : D.Phases G g α θ δ ϕ) (hg : D.uniform γ) (hv : Bound α g b)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (s : Finset T) (F : Finset ι) (i : ι) (d : ℕ) :
    Dressed D.label d H' 0 (bondBudget d k b γ + bondBudget d k b γ)
      (fun _ => D.contactChange e s G g α δ ϕ F i) := by
  have ht := D.bond_budget (H':=H') e hr hθ hg hv hk ∅ i d
  have hs : Dressed D.label d H' 0 (bondBudget d k b γ)
      (fun _ => if i ∈ F then 0 else D.mixedBond e s G g α δ ϕ i) := by
    split
    · exact (Dressed.null _ _ _).raise ht.1
    exact D.bond_budget e hr hθ hg hv hk s i d
  exact hs.sub ht

end Embed.Layout

end Exciton
