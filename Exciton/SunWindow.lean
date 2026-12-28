module

public import Exciton.SunSplit
public import Exciton.SunEdge

/-! The exact periodic kernel relative to the finite product on a neighborhood of one period. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def window (R : ℝ) := Set.Ioo (-1) (period R+1)

def rest (R h : ℝ) (n : ℕ) (y : ℝ) := 1 + edge R h n y + edge R h n (period R-y)
def restD (R h : ℝ) (n : ℕ) (y : ℝ) := edgeD R h n y - edgeD R h n (period R-y)
def restH (R h : ℝ) (n : ℕ) (y : ℝ) := edgeH R h n y + edgeH R h n (period R-y)

theorem rest_one (R h : ℝ) (n : ℕ) (y : ℝ) : 1 ≤ rest R h n y := by
  unfold rest
  linarith only [edge_nn R h n y,edge_nn R h n (period R-y)]

theorem Fine.window (q : Fine R h n d x) (hy : y ∈ Solis.window R) :
    train R h n y = bare R h n y * rest R h n y := by
  have hy' : -1 < period R-y := by linarith only [hy.2]
  rw [train,q.endpoint hy.1 hy',rest,edge,flank,flank,outside,
    sum_insert (top_out _),sum_insert (top_out _)]
  have he := sum_congr (s₁:=core n) rfl fun m hm => q.middle hm hy.1 hy'
  rw [he,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    core_reverse (fun m => series (part R h n m) y)]
  have hh := q.central y
  linarith only [hh]

theorem Fine.rest2 (q : Fine R h n d x) (hy : y ∈ Solis.window R) :
    Second (rest R h n) (restD R h n) (restH R h n) y := by
  have hx := q.edge2 hy.1
  have hz := q.edge2 (by linarith only [hy.2] : -1 < period R-y)
  have ht := (hasDerivAt_id' y).const_sub (period R)
  refine ⟨?_,?_,?_⟩
  · have hh := (hx.val.const_add 1).fun_add (hz.val.comp y ht)
    convert hh using 1
    · rfl
    unfold restD
    ring
  · have hh := hx.slope.fun_sub (hz.slope.comp y ht)
    convert hh using 1
    · rfl
    unfold restH
    ring
  exact hx.cont.add (hz.cont.comp ht.continuousAt)

theorem Fine.restD_cost (q : Fine R h n d x) (hy : y ∈ Solis.window R) :
    |restD R h n y| ≤ 2 * toll R d n := by
  rw [restD,two_mul]
  exact (abs_sub ..).trans (add_le_add (q.edgeD_le hy.1) (q.edgeD_le (by linarith only [hy.2])))

theorem Fine.restH_cost (q : Fine R h n d x) (hy : y ∈ Solis.window R) :
    |restH R h n y| ≤ 2 * toll R d n := by
  rw [restH,two_mul]
  exact (abs_add_le ..).trans (add_le_add (q.edgeH_le hy.1) (q.edgeH_le (by linarith only [hy.2])))

end Exciton.Solis
