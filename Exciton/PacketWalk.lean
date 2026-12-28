module

public import Exciton.MarginRoom
public import Exciton.TransferCost
public import Exciton.WalkCost

/-! Lipschitz count bias for the unprojected bilayer throughout the whole particle axis. -/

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

omit [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem margin_in [Nonempty T] (hm : D.margin m p) : D.first ≤ m ∧ m ≤ D.last := by
  have hp : 0 < Fintype.card T := Fintype.card_pos
  constructor
  · by_contra! hh
    have he := hm.1
    rw [Nat.sub_eq_zero_of_le hh.le,mul_zero] at he
    omega
  by_contra! hh
  have he := hm.2
  rw [Nat.sub_eq_zero_of_le hh.le,mul_zero] at he
  omega

theorem packet_ratio [Nonempty T] (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (h : Small γ b C t d) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hβ : 0 < β) (hs : 2*((p:ℝ)*K) * amount K β γ C t ≤ β*(γ/2))
    (hm : D.margin m p) (n : ℕ) :
    D.packet α g θ n β t ≤
      Real.exp (moveCost p K (amount K β γ C t) * |(n:ℝ)-m|) * D.packet α g θ m β t := by
  obtain ⟨hl,hu⟩ := D.margin_in hm
  let f := fun n => D.packet α g θ n β t
  by_cases hn : D.first ≤ n ∧ n ≤ D.last
  · refine inside_walk (f:=f) hl hu ?_ ?_ hn
    · intro j hj he
      exact D.shift_packet hr θ hd hb hw hg h hβ.le hK hβ hs (by omega) he (D.lower_ready hK hm hj)
    intro j hj he
    exact D.shift_packet hr θ hd hb hw hg h hβ.le hK hβ hs he (by omega) (D.raise_ready hK hm hj)
  have hy := amount_ge K hβ.le hg.1 C t
  exact far_walk (f:=f) hy (moveCost_le p K hy) hm.1 hm.2 (D.packet_one hr θ hl hu β t)
    (D.packet_cap hr θ hd hb hw hg h hβ.le hK n) hn

end Layout

end Embed

end Exciton
