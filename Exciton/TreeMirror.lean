module

public import Exciton.TreeExchange

/-! Exchange for any matched set of mirror contacts, using a count of majority sites. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    {t U a b : ℝ}


namespace Blocks
variable {S : Tree T K} (G : Blocks S) {v : Node T K → ℂ}

theorem tree_width (T K : Type) [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K] :
    Fermi.width (majority T K) = (Fintype.card K : ℝ) + 1 := by
  rw [Fermi.width,majority_card,minority_card]
  push_cast
  ring

theorem mirror (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hw : G.Wide a) (hh : G.Short b)
    {B I : Finset (Node T K)} (hbi : B ⊆ I) (hm : B ⊆ majority T K) (hp : B.Nonempty) :
    Rates S ht (parallel I)
      (a*(B.card:ℝ)^2/(4*b^2*((Fintype.card K:ℝ)+1))) (2*b*((Fintype.card K:ℝ)+1)) := by
  have hu : 0 < B.card := hp.card_pos
  let ℓ := Fermi.width (majority T K)
  have hℓ : 0 < ℓ := width_pos (majority_wins T K)
  rw [← tree_width T K,
    show a*(B.card:ℝ)^2/(4*b^2*ℓ) = a*(((B.card:ℝ)*(1/b))^2/ℓ)/4 by ring]
  apply G.control ht ha hb hw hh (diagonal_ok _ _) (by positivity)
  · apply le_trans _ (parallel_lower (S.minimal ht) (majority_wins T K) I)
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hℓ.le
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (fun x hx => G.bottom ht hb hh (hm hx))).trans
      (sum_le_sum_of_subset_of_nonneg hbi fun _ _ _ => weight_ge _ _)
  apply (parallel_upper _ _).trans
  have he : (∑ x, weightAt (S.net t) x) = Fermi.width (majority T K) := S.minimal ht
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => weight_ge _ _

end Blocks

end Grove

end Exciton
