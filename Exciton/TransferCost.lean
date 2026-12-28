module

public import Exciton.CancelFaults
public import Exciton.AllTransfers

/-! One-step comparison of two exact microscopic canonical partition functions. -/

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

def moveCost (p K : ℕ) (z : ℝ) :=
  ((p:ℝ) + 2*((p:ℝ)*K)*(K+1:ℝ))*(1+2*z)

theorem moveCost_le (p K : ℕ) (hz : 0 ≤ x) :
    (p:ℝ)*x ≤ moveCost p K x := by
  unfold moveCost
  exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (by linarith) hz (by positivity)

theorem shift_packet [Nonempty T] (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (h : Small γ b C t d) (he : 0 ≤ β) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hβ : 0 < β) (hs : 2*((p:ℝ)*K) * amount K β γ C t ≤ β*(γ/2))
    (hl : D.first ≤ m) (hu : m ≤ D.last)
    (hm : ∀ M : Mat (Fock Z), M.IsHermitian →
      Fintype.card T * massOf (sectionAt Z m m) M ≤
        ((p:ℝ)*K)*(D.room m k M + D.bad m M)) :
    D.packet α g θ m β t ≤ Real.exp (moveCost p K (amount K β γ C t)) * D.packet α g θ k β t := by
  let A := D.thermal (bundle α g θ) β t
  have ha := D.thermal_adj (bundle_adj α g θ) β t
  have hp : 0 ≤ D.packet α g θ m β t := mass_ge (section_cut ..) ha
  have hv : 0 ≤ D.packet α g θ k β t := mass_ge (section_cut ..) ha
  have hz := amount_ge K he hg.1 C t
  have hh := usable (mul_pos hβ (half_pos hg.1)) (by positivity : 0 ≤ (p:ℝ)*K)
    (hm A ha) (D.fault_density hr θ hd hb hw hg h he hK hl hu) hs
    (mul_nonneg (Nat.cast_nonneg _) hp)
  unfold moveCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) p)) (by positivity))) hv)
  exact absorb (by positivity : 0 < (Fintype.card T:ℝ)) (by positivity)
    (by positivity : (0:ℝ) ≤ K+1) hh (D.transfers hr θ hd hb hw hg h he hK hl hu _ k) hz hv

end Layout

end Embed

end Exciton
