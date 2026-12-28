module

public import Exciton.FerrySwitch

/-! Ordered propagation through a simple path of islands. -/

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

open Kraus
variable (f e : D.Config) {J : Finset ι}

variable {l : T} {n' : ℕ}

inductive Route (r : T → T → Prop) : T → T → Finset T → ℕ → Prop where
  | direct {a c : T} (h : r a c) (hne : a ≠ c) : Route r a c ∅ 1
  | extend {a l c : T} {s : Finset T} {n : ℕ} (h : Route r a l s n) (he : r l c)
      (hc : c ∉ insert a (insert l s)) : Route r a c (insert l s) (n+1)

omit [Fintype T] in
theorem Route.simple {r : T → T → Prop} (h : Route r a c s n) :
    a ≠ c ∧ a ∉ s ∧ c ∉ s ∧ (insert a (insert c s)).card = n+1 := by
  induction h with
  | direct he hn => simp [hn]
  | @extend l c s n h he hc ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    rw [card_insert_of_notMem (by simp [h₁,h₂]),card_insert_of_notMem h₃] at h₄
    simp only [mem_insert,not_or] at hc
    rw [card_insert_of_notMem (by simp [h₁,h₂,Ne.symm hc.1]),
      card_insert_of_notMem (by simp [hc]),card_insert_of_notMem h₃]
    exact ⟨Ne.symm hc.1,by simp [h₁,h₂],by simp [hc],by omega⟩

omit [Fintype T] in
theorem carry_join (hal : a ≠ l) (hac : a ≠ c) (hlc : l ≠ c) (hl : l ∉ s) :
    D.sendTo f e l c * D.carryAlong f e a l s =
      D.carryAlong f e a c (insert l s) := by
  have h := (D.unit_commute hal.symm (f l) (e l) (f a) (e a)).mul_left
    (D.unit_commute hac.symm (e c) (f c) _ _)
  rw [sendTo,carryAlong,carryAlong,D.units_add hl,← Matrix.mul_assoc,← Matrix.mul_assoc,h.eq,
    (D.unit_commute hlc (f l) (e l) (e c) (f c)).eq,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (D.unit l (f l) _),D.unit_times,ite_eq_left rfl,Matrix.mul_assoc]

end Layout

end Embed

end Exciton
