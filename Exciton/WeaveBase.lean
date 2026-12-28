module

public import Exciton.CargoPatch
public import Exciton.DeskHeat

/-! Finite tensor expansions with specified physical and spin supports. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Desk Filter Topology
open scoped Kronecker
variable {T Z I : Type} [Fintype Z] [DecidableEq Z]
    [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {j : Z → T} {s r : Finset T} {B C : Finset I} {M N : Mat (Fock Z)}
    {V W : (i : I) → Mat (X i)}
    {H K J L : Mat (Fock Z × Word X)}

def idleOff (B : Finset I) (V : (i : I) → Mat (X i)) := ∀ i ∉ B, V i = 1

inductive Tied (j : Z → T) (s : Finset T) (X : I → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (B : Finset I) :
    Mat (Fock Z × Word X) → Prop
  | region {M : Mat (Fock Z)} {V : (i : I) → Mat (X i)}
      (hm : Based j s M) (hv : idleOff B V) : Tied j s X B (M ⊗ₖ tensor V)
  | add {A A' : Mat (Fock Z × Word X)} (h : Tied j s X B A) (k : Tied j s X B A') :
      Tied j s X B (A+A')
  | coeff (z : ℂ) {A : Mat (Fock Z × Word X)} (h : Tied j s X B A) :
      Tied j s X B (z • A)

namespace Tied

omit [DecidableEq I] in
theorem inside (h : Based j s M) : Tied j s X B (innerCopy (Word X) M) := by
  change Tied j s X B (M ⊗ₖ (1:Mat (Word X)))
  rw [← tensor_one X]
  exact .region h fun _ _ => rfl

omit [DecidableEq I] in
theorem outside (h : idleOff B V) : Tied j s X B (outerCopy (Fock Z) (tensor V)) :=
  .region .one h

omit [DecidableEq I] in
theorem one : Tied j s X B 1 := by
  rw [← show innerCopy (Word X) (1:Mat (Fock Z)) = 1 from one_kronecker_one]
  exact inside .one

omit [DecidableEq I] in
theorem zero : Tied j s X B 0 := by
  rw [← map_zero (innerCopy (Word X) (Z:=Z))]
  exact inside .zero

theorem times (h : Tied j s X B H) (k : Tied j s X B K) : Tied j s X B (H*K) := by
  induction h with
  | add _ _ h₁ h₂ => rw [Matrix.add_mul]; exact h₁.add h₂
  | coeff z _ ih => rw [Matrix.smul_mul]; exact ih.coeff z
  | @region M V hm hv =>
    induction k with
    | add _ _ h₁ h₂ => rw [Matrix.mul_add]; exact h₁.add h₂
    | coeff z _ ih => rw [Matrix.mul_smul]; exact ih.coeff z
    | @region N W hn hw =>
      rw [← mul_kronecker_mul,tensor_mul]
      exact .region (hm.times hn) fun i hi => by rw [hv i hi,hw i hi,Matrix.one_mul]

theorem single {i : I} (hi : i ∈ B) (A : Mat (X i)) :
    Tied j s X B (outerCopy (Fock Z) (Desk.insertAt X i A)) := by
  exact outside (V:=Desk.localize X i A) (by
    intro k hk
    simp [localize,show k ≠ i from fun h => hk (h.symm ▸ hi)])

end Tied

end Embed.Layout

end Exciton
