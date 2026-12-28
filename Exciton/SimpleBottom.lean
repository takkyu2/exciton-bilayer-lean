module

public import Exciton.First

/-! Simplicity of the lowest eigenvalue in the physical sector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Filter Topology Metric
variable {I : Type} [Fintype I] [DecidableEq I] {P A B V : Mat I} {d u t β : ℝ}

def SimpleBottom (h : A.IsHermitian) := ∀ i j, h.eigenvalues i = bottom h →
  h.eigenvalues j = bottom h → i = j

open Cold Weak Magnet Filter Topology Metric
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U c : ℝ} {A B : E → ℝ} {z : ℂ}

theorem simple (h : Connected g U) (hm : m ≤ Fintype.card X) :
    SimpleBottom (H_hermitian g m U 0 0) := by
  let b := H_hermitian g m U 0 0
  let v := b.eigenvectorBasis
  let C (i : Sector X m) : Mat (Fixed X m) := Matrix.of fun x y => (v i).ofLp (x,y)
  have hc (i) (hi : b.eigenvalues i = bottom b) : First g U (C i) := by
    have hm := b.mulVec_eigenvectorBasis i
    rw [hi] at hm
    exact hm
  intro i j hi hj
  by_contra he
  have hn : C i ≠ 0 := by
    intro hz
    apply v.orthonormal.ne_zero i
    ext z
    exact congrArg (fun M => M z.1 z.2) hz
  let a := (C j).trace / (C i).trace
  have heq : v j = a • v i := by
    ext z
    exact congrArg (fun M => M z.1 z.2) (h.simple hm (hc i hi) (hc j hj) hn)
  have hr := orthonormal_iff_ite.mp v.orthonormal j j
  rw [ite_eq_left rfl] at hr
  have hw := orthonormal_iff_ite.mp v.orthonormal j i
  rw [ite_eq_right (Ne.symm he)] at hw
  nth_rw 2 [heq] at hr
  rw [inner_smul_right,hw,mul_zero] at hr
  exact zero_ne_one hr

end EdgeLimit

end Exciton
