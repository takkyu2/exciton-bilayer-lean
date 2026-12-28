module

public import Exciton.CoupledScalar

/-! Time-ordered words in a list representation, with the product form of the angular symbol. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

variable {J K : Mat (Pair n)} {L : List (Letter × ℝ)}

abbrev Pulse := Letter × ℝ
def elapsed (l : List Pulse) := (l.map Prod.snd).sum
def stepsValid (l : List Pulse) := ∀ x ∈ l, 0 ≤ x.2
def packet (H : Mat (Pair n)) (κ : ℝ) (l : List Pulse) :=
  (l.map (fun x => x.1.value n κ * evol H (x.2:ℂ))).prod

def markValue (v κ : ℝ) (z : ℂ) (x : Letter) :=
  phase z x.charge * (x.signal v κ:ℂ)

def marks (v κ : ℝ) (z : ℂ) (l : List Pulse) := (l.map fun x => markValue v κ z x.1).prod

theorem whole_order (k : ℕ) : Whole (List.finRange k) := by
  exact ⟨List.nodup_finRange k,fun i => List.mem_finRange i⟩

theorem enumerate {Y : Type} (l : List Pulse) (f : Pulse → Y) :
    ((List.finRange l.length).map (fun i => f (l.get i))) = l.map f := by
  change (List.finRange l.length).map (f ∘ l.get) = l.map f
  rw [← List.map_map]
  simp

theorem marks_factor (v κ : ℝ) (z : ℂ) (l : List Pulse) :
    marks v κ z l = phase z (l.map (fun x => x.1.charge)).sum *
      ((l.map (fun x => x.1.signal v κ)).prod:ℝ) := by
  induction l with
  | nil => simp [marks,phase]
  | cons x l ih =>
    rw [marks,List.map_cons,List.prod_cons,← marks,ih]
    simp only [markValue,phase,List.map_cons,List.sum_cons,List.prod_cons,Int.cast_add,
      add_mul,Complex.exp_add,Complex.ofReal_mul]
    ring

theorem on_list (ha : AccurateAt J v κ ε) (ht : elapsed L = 1) (hp : stepsValid L)
    (hk : Commute (mag n) K) (hz : |z.im| ≤ 1) :
    ‖(K * rotor n κ z * packet J κ L).trace - marks v κ z L * (exp J * K).trace‖ ≤
    ‖(exp J).trace‖ * (‖K‖ * (6144^L.length * ε)) := by
  let x := fun i => (L.get i).1
  let τ := fun i => (L.get i).2
  have hl := whole_order L.length
  have hw : Times τ := by
    refine ⟨fun i => hp _ (List.get_mem ..),?_⟩
    rw [← hl.sum]
    exact (congrArg List.sum (enumerate L Prod.snd)).trans ht
  have hh := ha _ _ hl x τ hw K hk z hz
  simp only [row,degreeOf,gainOf,← hl.sum,← hl.prod,Fintype.card_fin,x,τ] at hh
  rw [enumerate L (fun x => x.1.value n κ * evol J (x.2:ℂ)),
    enumerate L (fun x => x.1.charge),enumerate L (fun x => x.1.signal v κ),
    Complex.real_smul,← mul_assoc] at hh
  rw [marks_factor]
  exact hh

end Coupled

end Exciton
