module

public import Exciton.ChargeFamily

/-! A volume-independent bound of order t² for moving one or more bound pairs at zero temperature. -/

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

open Filter Topology

theorem fare_limit (p K d : ℕ) (γ b t : ℝ) :
    Tendsto (fun β => fare p K d β γ b t / β) atTop (𝓝 (slopePart p K d γ b t)) := by
  have hh := tendsto_const_nhds (x := fare p K d 0 γ b t) |>.div_atTop (tendsto_id (α := ℝ))
  have := hh.add_const (slopePart p K d γ b t)
  rw [zero_add] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
  dsimp
  rw [fare_affine p K d β,add_div,mul_div_cancel_left₀ _ hβ.ne']

theorem pair_slope [Nonempty T] (hr : Routed D.label G g α)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (ht : |t| ≤ weakRadius p K γ b d)
    (hm : D.margin m p) (hn : n ≤ Fintype.card Z) (θ : R → ℝ) :
    groundEnergy (D.assemble g t) m U (D.twist θ) (-D.twist θ) -
      groundEnergy (D.assemble g t) n U (D.twist θ) (-D.twist θ) ≤
      slopePart p K d γ b 1 * t^2 * |(n:ℝ)-m| := by
  have h : slopePart p K d γ b 1 * t^2 = slopePart p K d γ b t := by
    unfold slopePart toll
    ring
  rw [h]
  apply le_of_tendsto_of_tendsto
    ((free_limit _ (D.margin_fits hm) U _ _).sub (free_limit _ hn U _ _))
    ((fare_limit p K d γ b t).mul_const _)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (winter p K γ)] with β hβ hc
  exact D.charge_free hr θ hd hb hw hg hK hβ ht hc hm hn

end Layout


end Embed

end Exciton
