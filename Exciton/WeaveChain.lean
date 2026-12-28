module

public import Exciton.WeaveSplit

/-! Noncommutative time ordering is preserved when two disjoint subsystems are separated. -/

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

namespace Tied
variable [DecidableEq T] {E : Type} {l : List E} {Y W' : E → Mat (Fock Z × Word X)}

omit [DecidableEq T] in
theorem splice (hd : Disjoint s r) (hd' : Disjoint B C) (hh : Tied j s X B H) (hk : Tied j r X C K)
    (hy : ∀ a ∈ l, Tied j s X B (Y a)) (hw : ∀ a ∈ l, Tied j r X C (W' a)) (w : E → ℝ) :
    Passage.chain l w (fun a => Y a * W' a) (H+K) = Passage.chain l w Y H * Passage.chain l w W' K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hu := hw a (List.mem_cons_self ..)
    have hf (i) (hi : i ∈ l) := hy i (List.mem_cons_of_mem a hi)
    have hg (i) (hi : i ∈ l) := hw i (List.mem_cons_of_mem a hi)
    have he := ((hh.real (w a)).commute (hk.real (w a)) hd hd')
    have hc := (hu.times (hk.real (w a)).heat).commute (Tied.chain hh hf w) hd.symm hd'.symm
    rw [Passage.cons,Passage.cons,Passage.cons,ih hf hg,smul_add,Matrix.exp_add_of_commute _ _ he]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W' a), (hu.commute (hh.real (w a)).heat hd.symm hd'.symm).eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W' a),← Matrix.mul_assoc (W' a * _),hc.eq]
    simp only [Matrix.mul_assoc]

theorem separate [∀ i, Nonempty (X i)] (hd : Disjoint s r) (hd' : Disjoint B C) (hh : Tied j s X B H) (hk : Tied j r X C K)
    (hm : Tied j s X B J) (hn : Tied j r X C L)
    (hy : ∀ a ∈ l, Tied j s X B (Y a)) (hw : ∀ a ∈ l, Tied j r X C (W' a)) (w : E → ℝ) :
    meanTrace (J * L * Passage.chain l w (fun a => Y a * W' a) (H+K)) =
      meanTrace (J * Passage.chain l w Y H) * meanTrace (L * Passage.chain l w W' K) := by
  rw [splice hd hd' hh hk hy hw,← Matrix.mul_assoc,Matrix.mul_assoc J L,
    (hn.commute (Tied.chain hh hy w) hd.symm hd'.symm).eq,← Matrix.mul_assoc J,
    Matrix.mul_assoc (J * Passage.chain l w Y H)]
  exact (hm.times (Tied.chain hh hy w)).separated (hn.times (Tied.chain hk hw w)) hd hd'

end Tied

end Embed.Layout

end Exciton
