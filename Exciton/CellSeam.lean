module

public import Exciton.GroupedTwist
public import Exciton.ExchangeDecay

/-! A potential on every small set of destination islands, independent of the internal hopping pattern. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι T : Type} [DecidableEq ι] [Fintype ι] [DecidableEq T] [Fintype T]
    {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U h t : ℝ} {m n r k l p : ℕ} (D : Layout T (Point P) U)


def shortSeam (N : ι → ℕ) [∀ i, NeZero (N i)] (r : ι → ℝ) (e : Light D N) :=
  seam (fun i => P i*N i) r e.val

omit [Fintype T] [DecidableEq T] in
theorem light_potential (hn : ∀ i, n ≤ N i) (r : ι → ℝ) :
    Layout.LocalAngle (stack D N).label (loose D N) (shortSeam D N r) n := by
  intro s hs
  choose k hk hm using fun i => Weak.missing_level (hs.trans_le (hn i))
    (fun a => (a.2 i - 1).val)
  let p (a : T × Point N) (i : ι) : ℝ := if (a.2 i).val ≤ k i then r i else 0
  refine ⟨fun a => ∑ i, p a i,?_⟩
  rintro ⟨⟨x,i⟩,he⟩ hh
  change (stack D N).label (tip (x,i)) ∈ s at hh
  change (∑ j, p ((stack D N).label (tip (x,i))) j) -
      (∑ j, p ((stack D N).label x) j) =
    if (x i).val + 1 = P i*N i then r i else 0
  rw [← sum_sub_distrib,sum_eq_single i]
  · simp only [p,label,cell_succ]
    by_cases hb : P i ∣ (x i).val + 1
    · have hx := hm i _ hh
      simp only [label,cell_succ,ite_eq_left hb,add_sub_cancel_right] at hx
      rw [ite_eq_left hb]
      simp only [wrap_iff x i hb]
      exact jump _ (hk i) hx _
    rw [ite_eq_right hb,add_zero,sub_self,ite_eq_right (fun h => hb (wrap x i h).1)]
  · intro j _ hj
    simp only [p,label,cell_ne x hj,sub_self]
  simp

omit [Fintype T] [DecidableEq T] in
theorem light_small {r : ι → ℝ} (hr : ∀ i, |r i| ≤ 1) (e : Light D N) :
    |shortSeam D N r e| ≤ 1 := by
  unfold shortSeam seam
  split
  · exact hr _
  simp


end Tile

end Exciton
