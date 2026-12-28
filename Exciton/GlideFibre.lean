module

public import Exciton.GlideMesh

/-! The half-mesh map has multiplicity at most three even across the pivot. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

def residue (j : Grid n) : Fin 3 :=
  ⟨j.val+n+1-2*(half j).val, by unfold half; split <;> simp <;> omega⟩

theorem recover (j : Grid n) :
    j.val+n+1 = 2*(half j).val + (residue j).val := by
  unfold residue half
  split <;> simp <;> omega

theorem halfway (hM : 0 < M) (R : ℝ) (n : ℕ) :
    totalBell n (M/4) R ≤ 3 * totalBell n M R := by
  let splitAt := fun j : Grid n => (half j,residue j)
  have hinj : Function.Injective splitAt := by
    intro i j h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    apply Fin.ext
    have hi := recover i
    rw [ha,hb,← recover] at hi
    omega
  let b := fun p : Grid n × Fin 3 => bell M (sample R p.1)
  have ha : ∑ p, b p = 3 * totalBell n M R := by
    rw [Fintype.sum_prod_type,totalBell,mul_sum]
    apply sum_congr rfl
    intro i _
    simp [b]
  rw [← ha]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=univ.image splitAt)
    (subset_univ _) (fun p _ _ => (bell_pos ..).le))
  rw [sum_image hinj.injOn]
  apply sum_le_sum
  intro j _
  apply Real.exp_le_exp.mpr
  have ht := pow_le_pow_left₀ (by positivity) (half_small j R) 2
  rw [mul_pow,sq_abs,sq_abs] at ht
  change -(M/4 * sample R j ^ 2 / 4) ≤ -(M * sample R (half j) ^ 2 / 4)
  linarith [mul_le_mul_of_nonneg_left ht hM.le]

end Glide

end Exciton
