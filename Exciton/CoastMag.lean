module

public import Exciton.CoastUnit

/-! The centered projected source is supported on precisely the registers read by its islands. -/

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
open Desk Filter Topology Partitioned Clockwork Coupled
open scoped Kronecker
variable {O E : Type} [Fintype O] [DecidableEq O] {X : O → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    [Fintype E] [DecidableEq E] {n : ℕ} {l : List E} {Q : Finset O}
    {J₁ L : Mat (Fock Z × Word X)} {P W : ∀ i, Mat (X i)}
    {A : E → ∀ i, Mat (X i)}
variable {e : Word X ≃ D.Config} {f : T → O} {a c : T}

omit [Fintype Z] [DecidableEq Z] in
theorem spin_source_diag (s : Finset T) (z : ℂ) :
    D.spinSource s z = ∑ a ∈ s, ∑ i : D.Spin a,
      (z*((i.val:ℂ) - Fintype.card (D.piece a).X/2)) • D.nextSpin a i i := by
  ext u v
  have he (a : T) : D.put v a (v a) = v := by simp [put]
  simp only [spinSource,Desk.field,diagonal_apply,Matrix.sum_apply,Matrix.smul_apply,
    nextSpin,Matrix.of_apply,smul_eq_mul]
  by_cases h : u = v
  · subst u
    simp only [ite_true,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single (v a)]
    · simp [he,magnetAt]
    · intro i _ hi; simp [hi]
    simp
  rw [ite_eq_right h]
  symm
  refine sum_eq_zero fun a _ => sum_eq_zero fun i _ => ?_
  by_cases hi : i = v a
  · subst i; simp [he,Ne.symm h]
  simp [hi]

variable {D}
theorem Wired.spin_source (h : D.Wired e f) (hq : ∀ a ∈ s, f a ∈ Q)
    (s' : Finset T) (z : ℂ) :
    Tied D.label s' X Q (outerCopy (Fock Z) (Desk.pull e (D.spinSource s z))) := by
  rw [D.spin_source_diag]
  simp only [map_sum,map_smul]
  exact .sum _ fun a ha => .sum _ fun i _ => .coeff _ (h.based (hq a ha) _ i i)

theorem Wired.source_change (h : D.Wired e f) (hq : ∀ a ∈ s, f a ∈ Q)
    (z w : ℂ) : Tied D.label s X Q (D.sourceChange e s z w) :=
  (Tied.inside (D.source_based _ _ _)).sub (h.spin_source hq s _)

end Embed.Layout

end Exciton
