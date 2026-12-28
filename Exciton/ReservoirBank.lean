module

public import Exciton.ReservoirBlock

/-! Extensive estimates for any family of disjoint finite blocks with a common size bound. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

variable {T : Type} [Fintype T] {f : T → Data} {q : T → ℝ}
  {D : Data} {V ω δ η W : ℝ}

def population (q : T → ℝ) := ∑ i, q i
def bulkMean (f : T → Data) (t : ℝ) := ∑ i, (f i).mean t
def bulkVar (f : T → Data) (t : ℝ) := ∑ i, (f i).variance t
def expected (D : Data) (f : T → Data) (t : ℝ) := D.mean t + bulkMean f t

structure Bank (f : T → Data) (q : T → ℝ) (b L : ℝ) : Prop where
  blocks : ∀ i, Block (f i) (q i) b
  bounded : ∀ i, q i ≤ L

namespace Bank
variable (h : Bank f q b L)
include h

theorem population_ge : 0 ≤ population q :=
  sum_nonneg fun i _ => (h.blocks i).pos.le

theorem size : population q ≤ Fintype.card T * L := by
  simpa [population] using (sum_le_sum (s:=univ) fun i _ => h.bounded i)

theorem capacity (ht : 0 ≤ t) : bulkMean f t ≤ L * population q * t := by
  rw [bulkMean,population,Finset.mul_sum,Finset.sum_mul]
  exact sum_le_sum fun i _ => (h.blocks i).capacity ht (h.bounded i)

theorem saturation (F : ℝ) : F*(population q/2-bulkMean f (b*F)) ≤ 37*population q := by
  rw [bulkMean,population,Finset.sum_div,← sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun i _ => (h.blocks i).saturation F

theorem fluctuations (hb : b ≤ B) (ht : |t| ≤ H) :
    Fintype.card T * (seed L B H / 4) ≤ bulkVar f t ∧ bulkVar f t ≤ L*population q := by
  have he (i : T) := (h.blocks i).fluctuations (h.bounded i) hb ht
  constructor
  · simpa [bulkVar] using sum_le_sum (s:=univ) fun i _ => (he i).1
  rw [population,Finset.mul_sum]
  exact sum_le_sum fun i _ => (he i).2

end Bank

theorem rate_expected (D : Data) (f : T → Data) (t : ℝ) :
    HasDerivAt (expected D f) (D.variance t + bulkVar f t) t :=
  (D.rate_mean t).add (HasDerivAt.fun_sum fun i _ => (f i).rate_mean t)

theorem expected_continuous (D : Data) (f : T → Data) :
    Continuous (expected D f) :=
  continuous_iff_continuousAt.mpr fun t => (rate_expected D f t).continuousAt

end Reservoir

end Exciton
