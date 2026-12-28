module

public import Exciton.PulsePrefix

/-! The angular estimate with a leading free interval, including the empty word and a fixed measurement cut. -/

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

def packetHeat (J : Mat (Pair n)) (κ t : ℝ) (L : List Pulse) :=
  evol J (t:ℂ) * packet J κ L

def delayConstant (ε : ℝ) := (4*6144^2)*ε

theorem pulse_free (h : Zone n v g κ) (hv : 1 ≤ v)
    (ha : AccurateAt J v κ ε) (he : 0 ≤ ε) (ht : t + elapsed L = 1) (hs : 0 ≤ t)
    (hp : stepsValid L) (hk : Commute (mag n) K) (hz : |z.im| ≤ 1) :
    ‖(K * rotor n κ z * packetHeat J κ t L).trace -
      marks v κ z L * (exp J * K).trace‖ ≤
    ‖(exp J).trace‖ * (‖K‖ * (6144^L.length * delayConstant ε)) := by
  have hn := prefix_two ha ht hs hp hk hz
  have hr := hn (.hop true true) (.hop true false) (by decide)
  have hb := hn (.hop true false) (.hop true true) (by decide)
  have hi := hn (.pole true) (.pole true) rfl
  have hh := combine h hv (K * rotor n κ z) (evol J (t:ℂ) * packet J κ L)
    (marks v κ z L * (exp J * K).trace) (b:=‖(exp J).trace‖ * (‖K‖ * (6144^(L.length+2) * ε))) (by simpa only [red,blue,Letter.signal,one_mul] using hr)
    (by simpa only [blue,red,Letter.signal,one_mul] using hb) hi
    (prefix_one ha ht hs hp hk hz he)
  apply hh.trans
  rw [pow_add,delayConstant]
  exact le_of_eq (by ring)

end Coupled

end Exciton
