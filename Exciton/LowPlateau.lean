module

public import Exciton.Return
public import Exciton.Integrate
public import Exciton.ArrayWindow

/-! Low-temperature estimates on the original spinless fermions in the exact canonical sector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak Torus Torus.Plateau
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h U β : ℝ} {z : Source}

theorem cold_cluster (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale) (hb : threshold q ≤ β)
    (x y : Box (period a q) N) :
    ‖G (array a p q N h) (filling p N) U β 0 x y‖ ≤
      512 / 4^distance (cell (period a q) N x) (cell (period a q) N y) := by
  have hw := array_window a hp hpq ha N hi hh hu hb
  exact (array_cluster_of_coefficient a hpq ha hn hi hh hu hw.beta hw.coefficient x y).trans_eq
    (by ring)

theorem cold_stiffness (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hL : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale) (hb : threshold q ≤ β)
    {n : ℕ} (hn : ∀ i, n ≤ N i) {r s : ι → ℝ} (hr : ∀ i, |r i| ≤ 1) (hs : ∀ i, |s i| ≤ 1) :
    |stiffness (repeatCell _ N (pattern a p q 2 h)) (filling p N) U β r s| ≤
      6 * (Fintype.card (Box (period a q) N):ℝ)^2 / 4^n := by
  have hw := array_window a hp hpq ha N hi hh hu hb
  apply (array_stiffness_of_coefficient a hpq ha hL hi hh hu hw.beta hw.coefficient hn hr hs).trans
  let V := Fintype.card (Box (period a q) N)
  have hk : (links a ha N).card ≤ V * 3 := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left V hi
  have hk' : ((links a ha N).card:ℝ) ≤ (V:ℝ)*3 := by exact_mod_cast hk
  calc
    _ ≤ (V:ℝ) * (2 * (((V:ℝ)*3) / 4^n)) := by unfold V at *; gcongr
    _ = _ := by unfold V; ring

def cutoff (q : ℕ) : ℝ := min scale (Expansion.allowance (24*q) / (12 * threshold q))

theorem cutoff_pos (q : ℕ) [NeZero q] : 0 < cutoff q := by
  have ht : 0 < threshold q := by linarith [threshold_le q]
  exact lt_min scale_pos (div_pos (Expansion.allowance_pos _) (by positivity))

theorem cutoff_le (q : ℕ) : cutoff q ≤ scale := min_le_left _ _

theorem overlap_window (a : ι) (hi : Fintype.card ι ≤ 3) (hh : 0 ≤ h) (hh' : h ≤ cutoff q)
    (hb : 0 ≤ β) (ht : β ≤ threshold q) : allowed (period a q) β h := by
  have hC : 2 * incidenceBound (period a q) ≤ 24*q := by
    rw [incidenceBound,period_prod]
    calc
      _ ≤ 2 * (2 * (2 * q * 3)) := by gcongr
      _ = _ := by ring
  have hd : 0 < 12 * threshold q := by linarith [threshold_le q]
  have hc := (le_div_iff₀ hd).mp (hh'.trans (min_le_right _ _))
  rw [allowed,abs_of_nonneg hb]
  calc
    _ ≤ h * (12 * threshold q) := by rw [mul_comm h]; gcongr
    _ ≤ Expansion.allowance (24*q) := hc
    _ ≤ Expansion.allowance (2 * incidenceBound (period a q)) := by
      unfold Expansion.allowance Expansion.radius Expansion.useEdge
      gcongr

end Exciton.Cold
