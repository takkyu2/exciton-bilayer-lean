module

public import Exciton.FerryClose
public import Exciton.FrozenScale

/-! Exact contraction of the chosen transfer chain with the physical excitation operator in the canonical exterior heat. -/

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

def reading (a c : T) (x : (D.piece a).X) (y : (D.piece c).X) :=
  D.signal a x (e a) (f a) * conj (D.signal c y (e c) (f c))

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem reading_pos (ha : (e a).val = (f a).val+1) (hc : (e c).val = (f c).val+1)
    (x : (D.piece a).X) (y : (D.piece c).X) : 0 < D.reading f e a c x y :=
  mul_pos (D.signal_pos a x ha) (conj_strict (D.signal_pos c y hc))

omit [Fintype T] in
theorem close_flow (hac : a ≠ c) (ha : a ∉ s) (hc : c ∉ s)
    (x : (D.piece a).X) (y : (D.piece c).X) :
    D.carryAlong f e a c s * observe ((D.piece a).p x) ((D.piece c).p y) *
        D.targetCut f e a c s =
      D.reading f e a c x y • D.targetCut f e a c s := by
  rw [D.target_eq f e hac ha hc,carryAlong,observe]
  apply close_spectator
  · exact ((D.port_apart ha x true f).mul_left (D.port_apart hc y false f)).symm
  · exact ((D.apart_unit ha f f _ _).mul_left (D.apart_unit hc f f _ _)).symm
  · exact D.units_mul s f f f
  · exact close_pair (D.unit_commute hac _ _ _ _) (D.unit_commute hac.symm _ _ _ _)
      (D.port_commute hac.symm y false _) (D.bring a x _ _ _ _) (D.take c y _ _ _ _)

theorem read_flow (hr : Routed D.label G g α)
    (hac : a ≠ c) (ha : a ∉ s) (hc : c ∉ s)
    (h₁ : (e a).val = (f a).val+1) (h₂ : (e c).val = (f c).val+1)
    (x : (D.piece a).X) (y : (D.piece c).X) (m : ℕ) (β t : ℝ) :
    let C := insert a (insert c s)
    let A := D.thermal (mute (incident G C) (bundle α g 0)) β t
    (exp A * D.carryAlong f e a c s *
        (sectionAt Z m m * observe ((D.piece a).p x) ((D.piece c).p y))).trace.re =
      (D.reading f e a c x y).re * massOf (partAt m (D.targetCut f e a c s)) A := by
  intro C A
  have ht := D.hold_config (s:=C) (M:=A)
    (fun a ha i j => D.isolated_unit hr ha i j β t) (D.arrival f e c)
  have he := cyclic_close ht.stable.exp_left (ht.number m) (D.carry_keep f e h₁ h₂ s m)
    (D.target_range f e hac ha hc) (D.close_flow f e hac ha hc x y)
  rw [he,Complex.mul_re,← (Complex.pos_iff.mp (D.reading_pos f e h₁ h₂ x y)).2,
    zero_mul,sub_zero]
  rfl

end Layout

end Embed

end Exciton
