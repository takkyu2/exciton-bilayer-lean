module

public import Exciton.AlteredGrid
public import Exciton.ExchangeWindow

/-! Only contacts incident to the source island can change under a single-edge replacement. -/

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

namespace Tiling
variable {D} (A : Tiling D t) (hN : ∀ i, 3 ≤ N i)

open Weak Expansion
variable {β b x ω : ℝ} {f f' : Bond P N → ℝ}

omit [Fintype T] in
theorem alter_bound (D : Layout T (Point P) U) (hb : 1 ≤ b) (hf : ∀ i ∈ face P N, |f i| ≤ b) :
    Embed.Bound (group (stack D N).label (loose D N)) (alter D N f) (4*incidenceBound P*b) := by
  have hh := (external D N).scale (cap D N) (fun _ => by simp [loose])
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hh i) (by linarith : 0 ≤ b))
  rw [mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun j _ => ?_
  simp only [alter,loose,abs_one,one_mul]
  split
  next hi => exact hf _ hi
  exact (abs_one.trans_le hb)

omit [Fintype T] in
theorem unaltered (D : Layout T (Point P) U) {e : Bond P N}
    (hf : ∀ i ∈ face P N, i ≠ e → f' i = f i) :
    let H := external D N
    let α := group (stack D N).label (loose D N)
    ∀ i ∉ Layout.incident H.graph {(stack D N).label e.1},
      bundle α (alter D N f') 0 i = bundle α (alter D N f) 0 i := by
  intro H α i hi
  refine sum_congr rfl fun j hj => ?_
  have hm := (H.all.at_ends (mem_filter.mp hj).2).2
  have hj' : j.val ≠ e := by
    rintro rfl
    exact hi (Layout.in_incident.mpr ⟨_,mem_singleton_self _,hm⟩)
  simp only [Embed.link,alter]
  by_cases he : j.val ∈ face P N
  · rw [hf _ he hj']
  rw [ite_eq_right he,ite_eq_right he]

end Tiling

end Tile

end Exciton
