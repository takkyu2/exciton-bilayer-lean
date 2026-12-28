module

public import Exciton.ExteriorTrace

/-! Matrix units on the two factors, selected by the region containing the island. -/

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

def nextSpin (a : T) (i j : D.Spin a) : Mat D.Config :=
  Matrix.of fun w u => if j = u a ∧ D.put u a i = w then 1 else 0

theorem spin_step (a : T) (i j : D.Spin a) : D.MovesAs (D.unit a i j) (D.nextSpin a i j) := by
  intro u v
  by_cases he : j = u a <;> simp [D.change_one,nextSpin,he,ite_smul]

theorem MovesAs.unique {D : Layout T Z U} {H K : Mat D.Config}
    (h : D.MovesAs M H) (k : D.MovesAs M K) : H = K := by
  ext i j
  rw [← h.trace j i,← k.trace j i]

theorem pair_steps {a c : T} (hac : a ≠ c) (B : Mat (D.Spin a × D.Spin c)) :
    D.paired a c B =
      ∑ i, ∑ j, B i j • (D.nextSpin a i.1 j.1 * D.nextSpin c i.2 j.2) :=
  (D.paired_action hac B).unique (MovesAs.sum fun i => MovesAs.sum fun j =>
    ((D.spin_step a i.1 j.1).times (D.spin_step c i.2 j.2)).complex (B i j))

def outerCopy (X : Type) [DecidableEq X] : Mat Y →ₗ[ℂ] Mat (X × Y) where
  toFun := fun B => 1 ⊗ₖ B
  map_add' := fun _ _ => Matrix.kronecker_add ..
  map_smul' := fun _ _ => Matrix.kronecker_smul ..

def innerCopy (Y : Type) [DecidableEq Y] : Mat (Fock Z) →ₗ[ℂ] Mat (Fock Z × Y) where
  toFun := fun B => B ⊗ₖ 1
  map_add' := fun _ _ => Matrix.add_kronecker ..
  map_smul' := fun _ _ => Matrix.smul_kronecker ..

def mixedUnit (e : Y ≃ D.Config) (s : Finset T) (a : T) (i j : D.Spin a) :=
  if a ∈ s then D.unit a i j ⊗ₖ (1:Mat Y) else
    (1:Mat (Fock Z)) ⊗ₖ Desk.pull e (D.nextSpin a i j)

theorem transfer_unit (e : Y ≃ D.Config) (s : Finset T) (a : T) (i j : D.Spin a) :
    D.Transfer e s (D.unit a i j) (D.mixedUnit e s a i j) := by
  rw [mixedUnit]
  split
  next ha => exact Transfer.inside e (D.unit_based (e:=id) ha _ _)
  next ha => exact Transfer.outside e (D.unit_based (e:=id) (mem_compl.mpr ha) _ _) (D.spin_step a i j)

def mixedPair (e : Y ≃ D.Config) (s : Finset T) (a c : T) (B : Mat (D.Spin a × D.Spin c)) :=
  ∑ i, ∑ j, B i j • (D.mixedUnit e s a i.1 j.1 * D.mixedUnit e s c i.2 j.2)

theorem transfer_pair (e : Y ≃ D.Config) (s : Finset T) (a c : T) (B : Mat (D.Spin a × D.Spin c)) :
    D.Transfer e s (D.joinOp a c B) (D.mixedPair e s a c B) :=
  Transfer.sum _ fun _ _ => Transfer.sum _ fun _ _ =>
    ((D.transfer_unit e s a _ _).times (D.transfer_unit e s c _ _)).coeff _

end Embed.Layout

end Exciton
