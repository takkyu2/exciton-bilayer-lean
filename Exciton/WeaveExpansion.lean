module

public import Exciton.WeaveSeparate
public import Exciton.BeatRead

/-! A single rotation formula for arbitrary joint free evolution with product jumps. -/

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

namespace Partitioned
open Clockwork Coupled
variable {E : Type} [Fintype E] [DecidableEq E] {l : List E} {n : ℕ}
    {D : ∀ i, Mat (X i)} {A : E → ∀ i, Mat (X i)}

def selected (A : E → ∀ i, Mat (X i)) (S : Finset (Beats E n))
    (p : Beats E n) := fun i => pick S (fun q => A q.2 i) p

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] [Fintype E] in
theorem selected_eq (A : E → ∀ i, Mat (X i)) (S : Finset (Beats E n)) (p : Beats E n) :
    selected A S p = if p ∈ S then A p.2 else (fun i => (1:Mat (X i))) := by
  funext i
  by_cases hp : p ∈ S <;> simp [selected,pick,hp]

def rotationTrace (H J : Mat (Fock Z × Word X)) (A : E → ∀ i, Mat (X i))
    (c : E → ℂ) (l : List E) (n : ℕ) :=
  (J * rotation H (fun i => c i • outerCopy (Fock Z) (tensor (A i))) l (dt n) ^ n).trace /
    Fintype.card (Fock Z)

theorem rotate_expand (H J : Mat (Fock Z × Word X)) (A : E → ∀ i, Mat (X i))
    (c : E → ℂ) (hl : Whole l) (n : ℕ) :
    rotationTrace H J A c l n =
      ∑ S : Finset (Beats E n), Clockwork.bill c S *
        ((J * Passage.chain (rounds l n) (fun _ => stride E n)
          (fun p => outerCopy (Fock Z) (tensor (selected A S p))) H).trace /
            Fintype.card (Fock Z)) := by
  have ho := rounds_full hl n
  rw [rotationTrace,Clockwork.rotation,← rounds_mul]
  simp only [beat,smul_smul,← Complex.coe_smul (dt n) (c _ • _)]
  let jump (p : Beats E n) := outerCopy (Fock Z) (tensor (A p.2))
  have ht := unroll (fun p : Beats E n => factorAt c n p • jump p)
    (fun _ => exp (stride E n • H)) ho.once
  rw [ho.full,powerset_univ] at ht
  erw [ht]
  rw [Matrix.mul_sum,trace_sum,sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [separate_scale S jump _ (factorAt c n) ho,Matrix.mul_smul,trace_smul,smul_eq_mul,
    mul_div_assoc]
  have he : pick S jump = fun p => outerCopy (Fock Z) (tensor (selected A S p)) := by
    funext p
    rw [selected_eq]
    by_cases hp : p ∈ S
    · simp [pick,hp,jump]
    simp [pick,hp,tensor_one,
      show outerCopy (Fock Z) (1:Mat (Word X)) = 1 from one_kronecker_one]
  rw [he]
  rfl

theorem rotate_to_trace [Nonempty E] [∀ i, Nonempty (X i)] (H J : Mat (Fock Z × Word X))
    (A : E → ∀ i, Mat (X i)) (c : E → ℂ) (hl : Whole l) :
    Tendsto (rotationTrace H J A c l) atTop
      (𝓝 ((J * exp (H + outerCopy (Fock Z) (∑ e, c e • tensor (A e)))).trace /
        Fintype.card (Fock Z))) := by
  simp only [map_sum,map_smul]
  have he := (rotate_limit H (fun i => c i • outerCopy (Fock Z) (tensor (A i))) hl).const_mul J
  exact ((traceLinearMap (Fock Z × Word X) ℂ ℂ).toContinuousLinearMap.continuous.continuousAt.tendsto.comp
    he).div_const _

end Partitioned

end Embed.Layout

end Exciton
