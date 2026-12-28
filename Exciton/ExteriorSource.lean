module

public import Exciton.ExteriorCombine

/-! The two separately conserved microscopic particle sources on the original and spin spaces. -/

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

variable {z w : ℂ} {a : T}

def populationSource (Z : Type) [Fintype Z] [DecidableEq Z] (z w : ℂ) : Mat (Fock Z) :=
  z • species (Magnet.mass Z) false + w • species (Magnet.mass Z) true -
    ((z+w)*Fintype.card Z/2) • 1

def islandSource (a : T) (z w : ℂ) :=
  z • D.sizeAt a false + w • D.sizeAt a true -
    ((z+w)*Fintype.card (D.piece a).X/2) • (1:Mat (Fock Z))

def subSource (s : Finset T) (z w : ℂ) := ∑ a ∈ s, D.islandSource a z w

def magnetAt (a : T) (σ : D.Config) : ℝ :=
  ((σ a).val:ℝ) - Fintype.card (D.piece a).X/2

def spinSource (s : Finset T) (z : ℂ) :=
  Desk.field (fun σ => ∑ a ∈ s, D.magnetAt a σ) z

omit [DecidableEq T] in
theorem source_sum (z w : ℂ) : D.subSource univ z w = populationSource Z z w := by
  have hc := Fintype.card_congr (Equiv.ofBijective D.atSite D.bijective)
  change Fintype.card (Σ a, (D.piece a).X) = Fintype.card Z at hc
  rw [Fintype.card_sigma] at hc
  rw [subSource,populationSource,← hc,Nat.cast_sum,mul_sum,sum_div,Finset.sum_smul,
    ← D.sizes,← D.sizes,Finset.smul_sum,Finset.smul_sum,← sum_add_distrib,← sum_sub_distrib]
  rfl

omit [Fintype T] [DecidableEq T] in
theorem source_based (s : Finset T) (z w : ℂ) : Based D.label s (D.subSource s z w) :=
  Based.sum _ fun _ ha => (((D.size_based ha false).coeff z).plus
    ((D.size_based ha true).coeff w)).sub (.coeff _ .one)

theorem source_unit (a : T) (z w : ℂ) (u v : D.Config) :
    D.islandSource a z w * D.spinUnit u v =
      ((z+w)*D.magnetAt a u) • D.spinUnit u v := by
  have he (b : Bool) : D.sizeAt a b * D.spinUnit u v =
      ((u a).val:ℂ) • D.spinUnit u v := by
    rw [spinUnit,D.units_at (mem_univ a),← Matrix.mul_assoc,D.size_unit,Matrix.smul_mul]
  rw [islandSource,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.smul_mul,he,he,Matrix.one_mul,smul_smul,smul_smul,← add_smul,← sub_smul]
  congr 1
  unfold magnetAt
  push_cast
  ring

theorem source_action (s : Finset T) (z w : ℂ) :
    D.MovesAs (D.subSource s z w) (D.spinSource s (z+w)) := by
  intro u v
  rw [subSource,Matrix.sum_mul]
  simp only [D.source_unit,← Finset.sum_smul,← mul_sum,spinSource,Desk.field,diagonal_apply,
    ite_smul,zero_smul,Complex.ofReal_sum]
  simp

end Embed.Layout

end Exciton
