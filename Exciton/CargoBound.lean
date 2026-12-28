module

public import Exciton.CargoTrace

/-! Uniform contact and excitation factors with a second space and arbitrary timed spin letters. -/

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

variable [Nonempty Y] {E : Type} {l : List E} {w : E → ℝ} {p : ℝ}

def coreFamily (G : Links T ι) (V : ι → Mat (Fock Z)) (F : Finset ι) (β t : ℝ)
    (I : Finset ι) := D.contactCore G V F I β t

theorem spin_fares (hr : Routed D.label G g α) (θ : R → ℝ) (hG : G.Degree d)
    (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b) (hβ : 0 ≤ β)
    (he : 0 < ε) (hx : β*t^2 ≤ x) (ht : |t| ≤ allowedDew d γ b x ε)
    (hr' : Real.exp (-(β*γ)) ≤ ε) (N : Mat (Fock Z)) (W : Mat Y)
    (s : Finset T) (F : Finset ι) (r : Finset T) :
    fares D.label d (D.coreFamily G (bundle α g θ) F β t) 1
      (ε^(F.card+r.card) * ‖N‖ * ‖W‖)
      (contactTest F ((N ⊗ₖ W) * innerCopy Y (D.residueAt β (s \ footprint G F) r))) := by
  intro l V hl he'
  have hm := D.local_bound hr θ hG hg hb hv hβ (silent_overlay _ _) he hx ht hr'
    (l:=l) (w:=Prod.fst) (Y:=fun a => a.2.1) (p:=fun a => a.2.2)
    (fun a ha => (hl a ha).1) he' (fun a ha => (hl a ha).2) N s F r
  simp only [localChain,add_zero,Real.exp_zero,mul_one] at hm
  rw [tested,norm_mul]
  refine (mul_le_mul hm ((mean_bound _).trans (norm_mul_le ..)) (norm_nonneg _)
    (mul_nonneg (pow_nonneg he.le _) (mul_nonneg (norm_nonneg _) hl.cost))).trans_eq ?_
  unfold invoice
  ring

theorem cargo_bound (hr : Routed D.label G g α) (θ : R → ℝ) (hG : G.Degree d)
    (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b) (hβ : 0 ≤ β)
    (he : 0 < ε) (hx : β*t^2 ≤ x) (ht : |t| ≤ allowedDew d γ b x ε)
    (hr' : Real.exp (-(β*γ)) ≤ ε)
    (hc : Dressed D.label d (D.coreFamily G (bundle α g θ) F β t) 0 p (fun _ => L))
    (hw : ∀ a ∈ l, 0 ≤ w a) (hl : (l.map w).sum = 1)
    (N : Mat (Fock Z)) (W : Mat Y) (S : E → Mat Y)
    (s r : Finset T) :
    ‖Expansion.mixed (fun I => meanTrace ((N ⊗ₖ W) * innerCopy Y
      (D.residueAt β (s \ footprint G F) r) * Passage.chain l w
        (fun a => outerCopy (Fock Z) (S a))
        (innerCopy Y (D.contactCore G (bundle α g θ) F I β t) + L))) F‖ ≤
      ε^(F.card+r.card) * ‖N‖ * ‖W‖ * ((l.map fun a => ‖S a‖).prod * Real.exp p) := by
  have ha := hc.ordered hw S
  rw [hl,one_mul] at ha
  exact ha.2 _ _ (by positivity)
    (D.spin_fares hr θ hG hg hb hv hβ he hx ht hr' N W s F r)

end Embed.Layout

end Exciton
