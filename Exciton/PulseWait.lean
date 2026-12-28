module

public import Exciton.PulseFree

/-! Combine consecutive waiting times instead of paying for empty time slices. -/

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

abbrev Tick := Option Letter × ℝ

def silent (n : ℕ) (κ : ℝ) : Option Letter → Mat (Pair n)
  | none => 1
  | some a => a.value n κ

def nameOf (v κ : ℝ) (z : ℂ) : Option Letter → ℂ
  | none => 1
  | some a => markValue v κ z a

def effort : Option Letter → ℕ
  | none => 0
  | some _ => 1

def action (J : Mat (Pair n)) (κ : ℝ) (T : List Tick) :=
  (T.map fun x => silent n κ x.1 * evol J (x.2:ℂ)).prod

def tickCount (T : List Tick) := (T.map fun x => effort x.1).sum
def durationOf (T : List Tick) := (T.map Prod.snd).sum

def codename (v κ : ℝ) (z : ℂ) (T : List Tick) :=
  (T.map fun x => nameOf v κ z x.1).prod

theorem delete_waits (J : Mat (Pair n)) (v κ : ℝ) (z : ℂ) (T : List Tick)
    (hp : ∀ x ∈ T, 0 ≤ x.2) :
    ∃ t : ℝ, ∃ L : List Pulse, 0 ≤ t ∧ stepsValid L ∧ t + elapsed L = durationOf T ∧
      L.length = tickCount T ∧ action J κ T = packetHeat J κ t L ∧
      codename v κ z T = marks v κ z L := by
  induction T with
  | nil =>
    exact ⟨0,[],le_rfl,by simp [stepsValid],by simp [elapsed,durationOf],
      rfl,by simp [action,packetHeat,packet],rfl⟩
  | cons x T ih =>
    obtain ⟨t,L,ht,hL,he,hn,ha,hv⟩ := ih (fun y hy => hp y (.tail _ hy))
    have hx := hp x (.head _)
    obtain ⟨_|a,s⟩ := x
    · refine ⟨s+t,L,add_nonneg hx ht,hL,?_,?_,?_,?_⟩
      · simp [durationOf] at he ⊢
        rw [add_assoc,he]
      · simp [tickCount,effort] at hn ⊢; exact hn
      · rw [action,List.map_cons,List.prod_cons,← action,ha]
        simp only [silent,Matrix.one_mul,packetHeat,Complex.ofReal_add,evol_add,Matrix.mul_assoc]
      simp [codename,nameOf] at hv ⊢
      exact hv
    refine ⟨0,(a,s+t)::L,le_rfl,?_,?_,?_,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact add_nonneg hx ht
      exact hL y h
    · simp only [elapsed,List.map_cons,List.sum_cons,durationOf,zero_add] at he ⊢
      rw [add_assoc,he]
    · simp only [List.length_cons,hn,tickCount,List.map_cons,List.sum_cons,effort,Nat.add_comm]
    · rw [action,List.map_cons,List.prod_cons,← action,ha]
      simp only [packetHeat,packet_head,silent,Complex.ofReal_zero,evol_zero,Matrix.one_mul,
        Complex.ofReal_add,evol_add,Matrix.mul_assoc]
    rw [codename,List.map_cons,List.prod_cons,← codename,hv,marks_head,nameOf]

theorem tick_free (h : Zone n v g κ) (hv : 1 ≤ v) (ha : AccurateAt J v κ ε) (he : 0 ≤ ε)
    (T : List Tick) (ht : durationOf T = 1) (hp : ∀ x ∈ T, 0 ≤ x.2)
    (hk : Commute (mag n) K) (hz : |z.im| ≤ 1) :
    ‖(K * rotor n κ z * action J κ T).trace -
      codename v κ z T * (exp J * K).trace‖ ≤
    ‖(exp J).trace‖ * (‖K‖ * (6144^tickCount T * delayConstant ε)) := by
  obtain ⟨t,L,hs,hL,hh,hn,ha',hv'⟩ := delete_waits J v κ z T hp
  rw [ha',hv',← hn]
  exact pulse_free h hv ha he (hh.trans ht) hs hL hk hz

end Coupled

end Exciton
