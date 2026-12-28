module

public import Exciton.TreeWeights
public import Exciton.SeaCanonical

/-! Local lower weight and the charge cost in the physical finite tree. -/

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

theorem bottom (ht : 0 < t) (hb : 0 < b) (hh : G.Short b)
    {x : Node T K} (hx : x ∈ majority T K) : 1/b ≤ weightAt (S.net t) x := by
  rcases x with ((p|l)|i)
  · exact test_lower _ _ (G.kernel ht (G.label p)) (by change ‖G.mode (G.label p) (stem p)‖ = 1; rw [G.norm_stem,ite_eq_left rfl])
      (by rw [G.mode_score]; apply hh) hb
  · exact test_lower _ _ (G.kernel ht (some l)) (G.leaf_unit l)
      (by rw [G.mode_score]; apply hh) hb
  exact (joint_out i hx).elim

theorem vanishes (S : Tree T K) (ht : 0 < t) (i : T) :
    weightAt (S.net t) (joint i) = 0 := by
  have he : hopping (S.net t) *ᵥ (zeroBand (S.net t)).col (joint i) = 0 := by
    funext x
    exact congrArg (fun M => M x (joint i)) (null_eq (hopping_adj (S.net t)))
  exact congrArg Complex.re (S.joint_zero ((S.tree_kernel ht).mp he) i)

theorem min_weight (ht : 0 < t) (hb : 0 < b) (hh : G.Short b) :
    MinWeight (S.net t) (1/b) := by
  rintro ((p|l)|i)
  · exact .inr (G.bottom ht hb hh (stem_mem p))
  · exact .inr (G.bottom ht hb hh (leaf_mem l))
  exact .inl (vanishes S ht i)

theorem charge (ht : 0 < t) (hb : 0 < b) (hh : G.Short b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, 0 < U → U ≤ δ →
      ∀ m n k : ℕ, Fintype.card T ≤ m → m ≤ Fintype.card T + 1 + Fintype.card K →
        n ≤ Fintype.card (Node T K) → k ≤ Fintype.card (Node T K) →
        (U/(4*b)) * |(n:ℝ)-k| ≤ centeredCost (S.net t) m n k U := by
  obtain ⟨δ,hδ,h⟩ := island_charge (S.proper t) (S.alternating t)
    (by positivity) (G.min_weight ht hb hh)
  refine ⟨δ,hδ,fun U hu hU m n k hl hr hn hk => ?_⟩
  rw [show U/(4*b) = U*(1/b)/4 by ring]
  exact h U hU (S.connected ht hu) m n k (by rwa [minority_card]) (by rwa [majority_card]) hn hk

end Blocks

end Grove

end Exciton
