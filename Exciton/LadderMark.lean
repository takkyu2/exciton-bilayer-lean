module

public import Exciton.NumError
public import Exciton.EntryShift

/-! Strictness and signs of the marked transfer in the spin basis. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {V : Major X Y} {δ β b t θ : ℝ} {r : ℕ}

def step (i j : Spins L O') := i.1.val = j.1.val + 1 ∧ j.2.val = i.2.val + 1

theorem step_ne {i j : Spins L O'} (hs : step i j) : i ≠ j := by
  rintro rfl
  exact Nat.ne_of_lt (Nat.lt_succ_self _) hs.1

theorem rung_up {i j : Spins L O'} (hs : step i j) :
    0 < (rung L j.1.val:ℂ) ∧ 0 < (rung O' i.2.val:ℂ) := by
  have hi := band_hi i.1
  have hj := band_hi j.2
  obtain ⟨ht,hu⟩ := hs
  constructor
  · exact_mod_cast rung_pos (band_lo j.1) (Nat.lt_of_succ_le (by omega))
  · exact_mod_cast rung_pos (band_lo i.2) (Nat.lt_of_succ_le (by omega))

theorem conj_strict {z : ℂ} (hz : 0 < z) : 0 < conj z := by
  rwa [Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp hz).2.symm]

theorem conj_weak {z : ℂ} (hz : 0 ≤ z) : 0 ≤ conj z := by
  rwa [Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp hz).2.symm]

theorem probe_sign (h : Connected g U) (k : Connected f U)
    (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card)
    (x : X) (y : Y) (i j : Spins L O') :
    0 ≤ probeLaw h k hx hy x y i j ∧ (step i j → 0 < probeLaw h k hx hy x y i j) := by
  rw [probeLaw,Matrix.of_apply,probeEntry]
  by_cases hh : step i j
  · unfold step at hh
    rw [ite_eq_left hh]
    have hr := rung_up hh
    have hp := mul_pos (mul_pos (port_pos h hx x) hr.1)
      (conj_strict (mul_pos (port_pos k hy y) hr.2))
    exact ⟨hp.le,fun _ => hp⟩
  unfold step at hh
  rw [ite_eq_right hh]
  exact ⟨le_rfl,fun h => (hh h).elim⟩

theorem outgoing_sign {w : ℂ} (hw : 0 < w) (i j : Spins L O') :
    0 ≤ -outEntry L O' w i.1.val i.2.val j.1.val j.2.val ∧
    (step i j → 0 < -outEntry L O' w i.1.val i.2.val j.1.val j.2.val) := by
  rw [outEntry]
  by_cases hh : step i j
  · unfold step at hh
    rw [ite_eq_left hh,neg_mul,neg_mul,neg_neg]
    have hr := rung_up hh
    have hp := mul_pos (mul_pos hw hr.1) hr.2
    exact ⟨hp.le,fun _ => hp⟩
  unfold step at hh
  rw [ite_eq_right hh,neg_zero]
  exact ⟨le_rfl,fun h => (hh h).elim⟩


end Virtual

end Exciton
