module

public import Exciton.VortChart

/-! Frame coordinates parametrize exactly the range of the gradient projection. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Glaze MeasureTheory Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l w : List E}
    {v : E} {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {D : ℝ}


theorem chart_cov (l : List E) (p : E) :
    chart l (fun i => dot (l.get i) p) = cov l p := by
  induction l with
  | nil =>
    rw [chart_apply]
    have : IsEmpty (Fin ([] : List E).length) := ⟨fun i => Fin.elim0 i⟩
    exact sum_of_isEmpty ..
  | cons a l ih =>
    rw [chart_apply]
    erw [Fin.sum_univ_succ (n:=l.length)]
    rw [cov,LinearMap.add_apply,ray_apply,← ih,add_comm]
    rfl

theorem frame_entries (h : Frame l) (i j : Fin l.length) (hij : i ≠ j) :
    dot (l.get i) (l.get j) = 0 := by
  have hu := List.pairwise_iff_get.mp h.orth
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact hu i j h'
  rw [dot_swap]
  exact hu j i h'

theorem coefficient (h : Frame l) (t : Fin l.length → ℝ) (i : Fin l.length) :
    dot (l.get i) (chart l t) = t i := by
  rw [chart_apply,map_sum,sum_eq_single i]
  · rw [map_smul,dot_self,h.unit _ (l.get_mem i),one_pow,smul_eq_mul,mul_one]
  · intro j _ hji
    rw [map_smul,frame_entries h i j hji.symm,smul_zero]
  simp

theorem chart_inj (h : Frame l) : Function.Injective (chart l) := by
  intro t u he
  funext i
  exact (coefficient h t i).symm.trans ((congrArg (dot (l.get i)) he).trans (coefficient h u i))

theorem chart_range (h : Frame l) (p : E) :
    p ∈ LinearMap.range (chart l) ↔ cov l p = p := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [chart_apply,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,h.fix (l.get_mem i)]
  intro hp
  exact ⟨_,(chart_cov l p).trans hp⟩

end Exciton.Boreas.Vortex
