module

public import Exciton.FerryLocal
public import Exciton.FrozenInsert

/-! The ordered pair transfer leaves each internal island in the selected level. The two endpoints together preserve both counts. -/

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

def carryAlong (a c : T) (s : Finset T) :=
  D.unit a (f a) (e a) * D.unit c (e c) (f c) * D.units s f f

def arrival (c : T) := D.put f c (e c)

def targetCut (a c : T) (s : Finset T) :=
  D.units (insert a (insert c s)) (D.arrival f e c) (D.arrival f e c)

omit [Fintype T] in
theorem target_eq (hac : a ≠ c) (ha : a ∉ s) (hc : c ∉ s) :
    D.targetCut f e a c s =
      D.unit a (f a) (f a) * D.unit c (e c) (e c) * D.units s f f := by
  have hh : D.units s f (D.put f c (e c)) = D.units s f f := by
    simpa only [D.units_star] using congrArg Matrix.conjTranspose (D.unaffected hc f f (e c))
  rw [targetCut,arrival,D.units_add (show a ∉ insert c s by simp [hac,ha]),D.units_add hc,
    D.unaffected hc,hh,← Matrix.mul_assoc]
  simp [put,hac]

theorem carry_keep (ha : (e a).val = (f a).val+1) (hc : (e c).val = (f c).val+1)
    (s : Finset T) (m : ℕ) :
    Commute (sectionAt Z m m) (D.carryAlong f e a c s) := by
  refine Commute.mul_right ?_ (D.units_comm f f fun z _ => D.diag_section z _ m)
  rw [commute_iff_eq,← Matrix.mul_assoc,
    D.exchange_section a (f a) (e a) (m:=m+1) (k:=m) (by omega),
    Matrix.mul_assoc,D.exchange_section c (e c) (f c) (m:=m) (k:=m+1) (by omega),
    Matrix.mul_assoc]

omit [Fintype T] in
theorem target_range (hac : a ≠ c) (ha : a ∉ s) (hc : c ∉ s) :
    D.targetCut f e a c s * D.carryAlong f e a c s = D.carryAlong f e a c s := by
  have hh := (D.apart_unit ha f f (f a) (e a)).mul_left (D.apart_unit hc f f (e c) (f c))
  rw [D.target_eq f e hac ha hc,carryAlong,Matrix.mul_assoc _ (D.units s f f),
    ← Matrix.mul_assoc (D.units s f f),hh.symm.eq,Matrix.mul_assoc _ (D.units s f f),
    D.units_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (D.unit a _ _) (D.unit c _ _) (D.unit a _ _),
    (D.unit_commute hac.symm _ _ _ _).eq,← Matrix.mul_assoc,D.unit_times,ite_eq_left rfl,
    Matrix.mul_assoc (D.unit a _ _),D.unit_times,ite_eq_left rfl]

end Layout

end Embed

end Exciton
