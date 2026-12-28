module

public import Exciton.PulseCombine
public import Exciton.PulseList

/-! Insert one or two letters before an initial interval of free evolution. -/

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

theorem packet_head (J : Mat (Pair n)) (κ : ℝ) (x : Letter) (t : ℝ) (L : List Pulse) :
    packet J κ ((x,t)::L) = x.value n κ * evol J (t:ℂ) * packet J κ L := by simp [packet]

theorem marks_head (v κ : ℝ) (z : ℂ) (x : Letter) (t : ℝ) (L : List Pulse) :
    marks v κ z ((x,t)::L) = markValue v κ z x * marks v κ z L := by simp [marks]

theorem charge_cancel (a l : Letter) (hc : a.charge + l.charge = 0) (v κ : ℝ) (z : ℂ) :
    markValue v κ z a * markValue v κ z l = (a.signal v κ * l.signal v κ:ℝ) := by
  rw [markValue,markValue,mul_mul_mul_comm,phase,phase,← Complex.exp_add,
    ← add_mul,← add_mul,← Int.cast_add,hc]
  simp

theorem prefix_two (ha : AccurateAt J v κ ε) (ht : t + elapsed L = 1) (hs : 0 ≤ t)
    (hp : stepsValid L) (hk : Commute (mag n) K) (hz : |z.im| ≤ 1)
    (a l : Letter) (hc : a.charge + l.charge = 0) :
    ‖gapTrace (K * rotor n κ z) (evol J (t:ℂ) * packet J κ L)
      (marks v κ z L * (exp J * K).trace) (a.value n κ * l.value n κ)
        (a.signal v κ * l.signal v κ)‖ ≤
    ‖(exp J).trace‖ * (‖K‖ * (6144^(L.length+2) * ε)) := by
  have hh := on_list ha (L:=(a,0)::(l,t)::L)
    (by simp [elapsed] at ht ⊢; exact ht) (by
      simp only [stepsValid,List.mem_cons]
      rintro x (rfl|rfl|hx)
      · exact le_rfl
      · exact hs
      exact hp _ hx) hk hz
  rw [marks_head,marks_head,← mul_assoc (markValue v κ z a),charge_cancel a l hc,packet_head,packet_head] at hh
  simpa only [gapTrace,Complex.ofReal_zero,evol_zero,Matrix.mul_one,List.length_cons,
    Matrix.mul_assoc,mul_assoc] using hh

theorem prefix_one (ha : AccurateAt J v κ ε) (ht : t + elapsed L = 1) (hs : 0 ≤ t)
    (hp : stepsValid L) (hk : Commute (mag n) K) (hz : |z.im| ≤ 1) (he : 0 ≤ ε) :
    ‖gapTrace (K * rotor n κ z) (evol J (t:ℂ) * packet J κ L)
      (marks v κ z L * (exp J * K).trace) (ivory n κ) (κ*v/2)‖ ≤
    ‖(exp J).trace‖ * (‖K‖ * (6144^(L.length+2) * ε)) := by
  have hh := on_list ha (L:=(.pole true,t)::L)
    (by simp [elapsed] at ht ⊢; exact ht) (by
      simp only [stepsValid,List.mem_cons]
      rintro x (rfl|hx)
      · exact hs
      exact hp _ hx) hk hz
  have hu := le_trans hh (show _ ≤ ‖(exp J).trace‖ * (‖K‖ * (6144^(L.length+2) * ε)) by
    rw [List.length_cons]
    gcongr <;> norm_num)
  have hm : markValue v κ z (.pole true) = ((κ*v/2:ℝ):ℂ) := by
    simp [markValue,phase,Letter.charge,Letter.signal]
  simpa only [gapTrace,packet_head,marks_head,hm,ivory,Matrix.mul_assoc,mul_assoc] using hu

end Coupled

end Exciton
