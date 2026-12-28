module

public import Exciton.CellBudget

/-! Cell-wise trial potentials have no cost on the dense graph. -/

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


variable (v : Point N → ℝ)

omit [Fintype T] [DecidableEq T] in
theorem dense_grad (i : (stack D N).Strong) :
    grad (stack D N).dense (v ∘ cell P N) i = 0 := by
  obtain ⟨⟨a,s⟩,j⟩ := i
  let f := (D.piece a).f
  change v (cell P N (copies D N ⟨(a,s),f.dst j⟩)) -
    v (cell P N (copies D N ⟨(a,s),f.src j⟩)) = 0
  rw [(address ..).2,(address ..).2,sub_self]

omit [Fintype T] [DecidableEq T] in
theorem lower_grad (i : Light D N) :
    |grad (loose D N) (v ∘ cell P N) i| ≤
      |grad (grid (0 : Edge N → ℝ)) v (cell P N i.val.1,i.val.2)| := by
  obtain ⟨⟨x,i⟩,he⟩ := i
  change |v (cell P N (tip (x,i))) - v (cell P N x)| ≤ _
  rw [cell_tip]
  split
  · exact le_rfl
  rw [sub_self,abs_zero]
  exact abs_nonneg _

omit [Fintype T] in
theorem lower_price :
    ∑ i, grad (loose D N) (v ∘ cell P N) i ^ 2 ≤
      Fintype.card (Point P) * (∑ i, grad (grid (0 : Edge N → ℝ)) v i ^ 2) := by
  let f (i : Edge N) := grad (grid (0 : Edge N → ℝ)) v i ^ 2
  let r (i : Bond P N) := f (cell P N i.1,i.2)
  let S := univ.image (Subtype.val : Light D N → Bond P N)
  calc
    _ ≤ ∑ i : Light D N, r i.val := sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (lower_grad D v i) 2
    _ = ∑ i ∈ S, r i := (sum_image (f:=r) Subtype.val_injective.injOn).symm
    _ ≤ ∑ i, r i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      let g (x : Point P × Point N) := ∑ i, f (x.2,i)
      change ∑ x, g (coordinates P N x) = _ * ∑ i, f i
      rw [(coordinates P N).sum_comp g,Fintype.sum_prod_type,Fintype.sum_prod_type]
      simp [g]


end Tile

end Exciton
