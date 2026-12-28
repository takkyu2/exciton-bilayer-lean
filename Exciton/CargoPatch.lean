module

public import Exciton.CargoAmend
public import Exciton.ExteriorPrice

/-! A normalized trace estimate with no payment on untouched islands or spectator dimensions. -/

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

variable {E : Type} {l : List E} {u : E → ℝ}

/-- Joint normalized trace, relative only to the dimension fraction of the replaced low bands. -/
def patchTrace (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (s : Finset T) (F : Finset ι) (r : Finset T) (J L : Mat (Fock Z × Y))
    (l : List E) (u : E → ℝ) (S : E → Mat Y) :=
  Expansion.mixed (fun I => meanTrace (J * innerCopy Y (D.residueAt β (s \ footprint G F) r) *
    Passage.chain l u (fun a => outerCopy (Fock Z) (S a))
      (innerCopy Y (D.contactCore G V F I β t) + L))) F / meanTrace (D.force s)

def patchCost (d k : ℕ) (b γ x C : ℝ) :=
  Real.exp (amendmentBudget d k b γ x C) * 4^k

theorem patch_estimate [Nonempty Y] (e : Y ≃ D.Config)
    (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ) (hG : G.Degree d)
    (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b) (hβ : 0 ≤ β)
    (he : 0 < ε) (hx : β*t^2 ≤ x) (ht : |t| ≤ allowedDew d γ b x ε)
    (hr' : Real.exp (-(β*γ)) ≤ ε) (hk : ∀ a, Fintype.card (D.piece a).X ≤ k)
    (hz : ‖z‖+‖w‖ ≤ C) (hu : ∀ a ∈ l, 0 ≤ u a) (hl : (l.map u).sum = 1)
    (N : Mat (Fock Z)) (W P : Mat Y) (S : E → Mat Y)
    (s : Finset T) (F : Finset ι) (r : Finset T) :
    ‖D.patchTrace G (bundle α g θ) β t s F r (N ⊗ₖ W)
      (D.amendments e s G g α δ ϕ (β*t^2) F z w + outerCopy (Fock Z) P) l u S‖ ≤
      ε^(F.card+r.card) * patchCost d k b γ x C ^ s.card *
        (‖N‖ * ‖W‖ * Real.exp ‖P‖) * (l.map fun a => ‖S a‖).prod := by
  have ha := D.amendments_budget (H':=D.coreFamily G (bundle α g θ) F β t)
    e hr hθ hG hg hv hk hz s F ((abs_of_nonneg (by positivity : 0 ≤ β*t^2)).le.trans hx)
  have hh := D.cargo_bound hr θ hG hg hb hv hβ he hx ht hr'
    (ha.add (Dressed.bare P)) hu hl N W S s r
  rw [patchTrace,div_eq_mul_inv,norm_mul]
  refine (mul_le_mul hh (D.force_price hk s) (norm_nonneg _) ((norm_nonneg _).trans hh)).trans_eq ?_
  rw [Real.exp_add,Real.exp_nat_mul,patchCost,mul_pow]
  ring

end Embed.Layout

end Exciton
