module

public import Exciton.ReservoirEntry

/-! Spin reversal symmetry of a diagonal spectral measure, before retuning the mean. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

open Coupled Virtual
open scoped ComplexOrder ComplexConjugate
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {A : Mat X} {i j : X}

theorem balanced_of (D : Data) (e : Equiv.Perm D.X)
    (hp : ∀ i, D.point (e i) = -D.point i)
    (hw : ∀ i, D.logWeight (e i) = D.logWeight i) : D.Balanced := by
  have he : D.mean 0 = -D.mean 0 := by
    unfold Data.mean
    conv_lhs => rw [← Equiv.sum_comp e (fun i => D.prob 0 i * D.point i)]
    simp only [Data.prob,Data.weight,Data.exponent,hp,hw,zero_mul,add_zero,mul_neg,
      Finset.sum_neg_distrib,neg_zero]
  exact (show D.mean 0 = 0 by linarith)

theorem exp_invariant (e : Equiv.Perm X) (he : ∀ i j, A (e i) (e j) = A i j) :
    ∀ i j, exp A (e i) (e j) = exp A i j := by
  let R := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hr : R A = A := by ext i j; exact he i j
  have hc : Continuous R := R.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have ht := (expSeries_hasSum_exp (𝕂:=ℂ) A).map R.toAddMonoidHom hc
  have hh : R (exp A) = exp A := by
    apply HasSum.unique _ (expSeries_hasSum_exp (𝕂:=ℂ) A)
    change HasSum (fun k => R (expSeries ℂ (Mat X) k (fun _ => A))) (R (exp A)) at ht
    simpa only [expSeries_apply_eq,
      map_smul,map_pow,hr] using ht
  exact fun i j => congrArg (fun M : Mat X => M i j) hh

def invert (X : Type) [Fintype X] [DecidableEq X] : Equiv.Perm (Finset X) :=
  Function.Involutive.toPerm (fun p => pᶜ) (fun p => compl_compl p)

def ordinate (p : Finset X) : ℝ := (p.card:ℝ) - Fintype.card X / 2

theorem ordinate_flip (p : Finset X) : ordinate (invert X p) = -ordinate p := by
  change ordinate pᶜ = _
  rw [ordinate,ordinate,card_compl,Nat.cast_sub (card_le_univ _)]
  ring

omit [DecidableEq X] in
theorem ordinate_bound (p : Finset X) : |ordinate p| ≤ Fintype.card X / 2 := by
  have he : (p.card:ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ p
  rw [ordinate,abs_le]
  constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) p.card)]

end Reservoir

end Exciton
