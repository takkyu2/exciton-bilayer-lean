module

public import Exciton.ReservoirCost
public import Exciton.ReservoirFloor

/-! Finite components of spin one-half sites supply both capacity and number fluctuations. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

/-- The number q counts the singly occupied sites in the block. -/
structure Block (D : Data) (q b : ℝ) : Prop where
  count : 1 ≤ q
  cold : 1 ≤ b
  size : (Fintype.card D.X:ℝ) ≤ Real.exp q
  magnet : D.Bounded (q/2)
  energy : ∀ i, |D.logWeight i| ≤ 18*b*q
  balanced : D.Balanced
  top : ∃ i, D.point i = q/2
  pair : ∃ i j, D.point i - D.point j = 1

def seed (L B T : ℝ) := Real.exp (-(2*(18*B*L+T*L)+L))

theorem seed_pos (L B T : ℝ) : 0 < seed L B T := Real.exp_pos _

namespace Block
variable {D : Data} {q T : ℝ} (h : Block D q b)
include h

theorem pos : 0 < q := zero_lt_one.trans_le h.count

theorem capacity (ht : 0 ≤ t) (hl : q ≤ L) : D.mean t ≤ L*q*t := by
  have hp := h.pos
  apply (D.mean_le h.balanced h.magnet ht).trans
  exact mul_le_mul_of_nonneg_right (by nlinarith) ht

theorem saturation (F : ℝ) : F*(q/2-D.mean (b*F)) ≤ 37*q := by
  obtain ⟨i,hi⟩ := h.top
  have hh := D.gap_cost (b*F) i h.size (fun j => (le_abs_self _).trans (h.energy j))
  rw [hi] at hh
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h.cold)
  nlinarith [(abs_le.mp (h.energy i)).1,h.pos,h.cold]

theorem adjacent (hl : q ≤ L) (hb : b ≤ B) (ht : |t| ≤ T) : D.Adjacent t (seed L B T) := by
  have hp := h.pos
  have hc := zero_lt_one.trans_le h.cold
  have hB := hc.trans_le hb
  have hh (i : D.X) : |D.exponent t i| ≤ 18*B*L+T*L := by
    apply (abs_add_le ..).trans
    rw [abs_mul]
    apply add_le_add ((h.energy i).trans (by gcongr))
    exact mul_le_mul ht ((h.magnet i).trans (by linarith))
      (abs_nonneg _) ((abs_nonneg _).trans ht)
  have hk := D.prob_floor (h.size.trans (Real.exp_le_exp.mpr hl)) hh
  obtain ⟨i,j,hij⟩ := h.pair
  exact ⟨i,j,hij,hk i,hk j⟩

theorem fluctuations (hl : q ≤ L) (hb : b ≤ B) (ht : |t| ≤ T) :
    seed L B T / 4 ≤ D.variance t ∧ D.variance t ≤ L*q := by
  have hp := h.pos
  exact ⟨D.var_floor (h.adjacent hl hb ht) (seed_pos ..).le,
    (D.var_bound _ h.magnet).trans (by nlinarith)⟩

end Block

end Reservoir

end Exciton
