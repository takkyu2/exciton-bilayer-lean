module

public import Exciton.Molecule

/-! The two charges and a strictly positive local excitation cost in the rotated basis. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

abbrev Q := ℤ × ℤ
def tag (b : Bool) : Q := if b then (0,1) else (1,0)
def read (b : Bool) (q : Q) := if b then q.2 else q.1

def mass (q : Q) := q.1.natAbs + q.2.natAbs

@[simp] theorem mass_zero : mass 0 = 0 := rfl

theorem mass_subadd (q r : Q) : mass (q+r) ≤ mass q + mass r := by
  simp only [mass,Prod.fst_add,Prod.snd_add]
  omega

variable {X : Type} [Fintype X] [DecidableEq X]

def occupied (d : Pairing X) := univ.filter fun x => d.high x = false
def headCount (d : Pairing X) := (occupied d).card
def dir (d : Pairing X) (x : X) : ℤ := if d.high x then 1 else -1
def ch (d : Pairing X) (u : Mode X) : Q := if d.high u.1 then tag u.2 else -tag u.2
def potential (d : Pairing X) : ℝ := if d.dilute then -1 else 1
def cost (d : Pairing X) (x : X) : ℕ :=
  if d.mate x = x then 1 else if d.high x = d.dilute then 3 else 1

def qsum (d : Pairing X) (s : Space X) := ∑ u ∈ s, ch d u
def energy (d : Pairing X) (s : Space X) := ∑ u ∈ s, cost d u.1
def refEnergy (d : Pairing X) := ∑ x ∈ occupied d, cost d x

omit [Fintype X] [DecidableEq X] in
@[simp] theorem mass_ch (d : Pairing X) (u : Mode X) : mass (ch d u) = 1 := by
  rcases u with ⟨x,b⟩
  cases b <;> cases h : d.high x <;> simp [tag,mass,ch,h]

omit [Fintype X] in
theorem mass_le (d : Pairing X) (s : Space X) : mass (qsum d s) ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [qsum]
  | @insert u s hu ih =>
    rw [qsum,sum_insert hu,card_insert_of_notMem hu]
    apply (mass_subadd ..).trans
    rw [mass_ch,add_comm]
    exact Nat.add_le_add_right ih _

omit [Fintype X] in
theorem energy_bounds (d : Pairing X) (s : Space X) :
    s.card ≤ energy d s ∧ energy d s ≤ 3*s.card := by
  have he (x : X) : 1 ≤ cost d x ∧ cost d x ≤ 3 := by unfold cost; split_ifs <;> decide
  constructor
  · simpa only [sum_const,smul_eq_mul,mul_one] using! sum_le_sum (s := s)
      fun u _ => (he u.1).1
  · simpa only [sum_const,smul_eq_mul,mul_comm] using! sum_le_sum (s := s)
      fun u _ => (he u.1).2

omit [Fintype X] in
theorem energy_zero (d : Pairing X) (s : Space X) : energy d s = 0 ↔ s = ∅ := by
  have := (energy_bounds d s).1
  simp only [← card_eq_zero (s := s)]
  constructor
  · omega
  intro h
  rw [card_eq_zero.mp h,energy,sum_empty]

theorem occup_apply (d : Pairing X) (x : X) (b : Bool) (s t : Space X) :
    occup d x b s t =
    if s = t then (if d.high x then (if (x,b) ∈ s then 1 else 0)
      else (if (x,b) ∈ s then 0 else 1)) else 0 := by
  have he : bit (x,b) true * bit (x,b) false = diagonal (fun u =>
      if (x,b) ∈ u then (1:ℂ) else 0) := by simpa using bit_number (x,b) true
  have hf : bit (x,b) false * bit (x,b) true = diagonal (fun u =>
      if (x,b) ∈ u then (0:ℂ) else 1) := by
    rw [show bit (x,b) true = bit (x,b) (!false) from rfl,bit_number]
    congr 1
    ext u
    by_cases h : (x,b) ∈ u <;> simp [h]
  unfold occup raw
  cases d.high x <;> simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_true,
    Bool.not_false,he,hf,diagonal_apply]

def rawCount (d : Pairing X) (s : Space X) (b : Bool) :=
  ∑ x, if (x,b) ∈ s then dir d x else 0

theorem read_sum {J : Type} (f : J → Q) (s : Finset J) (b : Bool) :
    read b (∑ u ∈ s, f u) = ∑ u ∈ s, read b (f u) := by
  classical
  induction s using Finset.induction_on with
  | empty => cases b <;> simp [read]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    cases b <;> rfl

theorem read_qsum (d : Pairing X) (s : Space X) (b : Bool) :
    read b (qsum d s) = rawCount d s b := by
  rw [qsum,read_sum,← show univ.filter (fun u => u ∈ s) = s by simp,sum_filter,
    Fintype.sum_prod_type,rawCount]
  refine sum_congr rfl fun x _ => ?_
  cases b <;> cases h : d.high x <;> simp [read,ch,tag,dir,h]

end Orbital
end Exciton
