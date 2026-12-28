module

public import Exciton.ReserveExchange
public import Exciton.Explore

/-! The partition ratio for turning off a list of hopping corrections is paid only on the omitted contacts. -/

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

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

open Expansion Cascade
variable {ρ : ℝ} {Y : Finset ι}


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

def blendedZ (G : Links T ι) (α : R → ι) (g : Net Z R) (m : ℕ) (β t : ℝ) (Y : Finset ι) :=
  massOf (sectionAt Z m m) (D.blend G (bundle α g 0) Y β t)

theorem blended_empty (G : Links T ι) (α : R → ι) (g : Net Z R) (m : ℕ) (β t : ℝ) :
    D.blendedZ G α g m β t ∅ = D.packet α g 0 m β t := by
  simp [blendedZ,blend_switch,packet]

theorem cost_ok (c₀ : ℕ) : 1 + Expansion.small c₀*9 ≤ miss c₀ := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [add_comm]
  apply add_le_add_left
  unfold Expansion.small Expansion.cost useEdge
  field_simp
  linarith [Nat.cast_nonneg (α:=ℝ) c₀]

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem step_cost [Nonempty T] (hy : D.concord G g α Y)
    (hε : 0 < ε) (hx : β*t^2 ≤ x) (ht : |t| ≤ mixingRadius p K d γ b x ε)
    (hi : i ∉ Y) :
    let Z' := D.blendedZ G α g m β t
    |Z' (insert i Y) - Z' Y| ≤ ε*9*Z' Y := by
  intro Z'
  have hh := q.reserve_equal hy hε hx ht (N:=1) (by simp)
    (F:={i}) (disjoint_singleton_right.mpr hi)
  rw [show ({i}:Finset ι) = insert i ∅ by rfl,mixed_insert _ (by simp),
    mixed_empty,mixed_empty] at hh
  simp at hh
  rw [abs_sub_comm]
  exact (Complex.abs_re_le_norm _).trans hh

theorem missing_cost [Nonempty T] (hy : D.concord G g α Y)
    (hx : β*t^2 ≤ x) (ht : |t| ≤ mixingRadius p K d γ b x (Expansion.small c₀)) :
    D.blendedZ G α g m β t Y ≤ miss c₀^Y.card * D.packet α g 0 m β t := by
  induction Y using Finset.induction_on with
  | empty => simp [blended_empty]
  | @insert i Y hi ih =>
    have hy' : D.concord G g α Y := fun j hj => hy j (mem_insert_of_mem hj)
    have hh := (abs_le.mp (q.step_cost hy' (small_pos c₀) hx ht hi)).2
    have hz : 0 ≤ D.blendedZ G α g m β t Y := mass_ge (section_cut ..) (q.blend_control 0 Y).adj
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih hy') (miss_pos _).le)
    apply le_trans _ (mul_le_mul_of_nonneg_right (cost_ok c₀) hz)
    linarith only [hh]

end Budget
end Layout

end Embed

end Exciton
