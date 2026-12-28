module

public import Exciton.EncloseDensity
public import Exciton.LogSpin

/-! Truncation of the physical exciton correlation at arbitrary separation. -/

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
variable {m k p j : ℕ} {y : ℝ}

theorem exciton_tail [Nonempty T] (hr : Routed D.label G g α) (hθ : D.Phases G g α 0 δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hy : 0 < y) (hl : y ≤ β*t^2) (hx : β*t^2 ≤ x)
    (hρ : 0 < ρ) (ht : |t| ≤ rareRadius p k d γ b y x ρ)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hm : D.margin m p)
    (hj : ρ * Fintype.card T ≤ (j:ℝ)) (z w : Z) :
    |(Exciton.G (D.assemble g t) m U β 0 z w).re -
      (D.truncated G (bundle α g 0) β t m (observe z w) j).re / D.packet α g 0 m β t| ≤
        3 * Real.exp (-(j:ℝ)) := by
  have hp := zero_lt_one.trans_le (D.packet_one hr 0 (D.margin_in hm).1 (D.margin_in hm).2 β t)
  have hh := (Complex.abs_re_le_norm _).trans (D.rare_tail hr hθ hG hg hb hv hy hl hx hρ ht hk hm
    (fun s => D.observe_divides s z w) hj)
  rw [Complex.div_ofReal_re,Complex.sub_re,D.read_physical hr.proper α m (D.margin_fits hm),
    sub_div,mul_div_cancel_left₀ _ hp.ne'] at hh
  exact hh

end Embed.Layout

end Exciton
