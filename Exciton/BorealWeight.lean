module

public import Exciton.BorealStar

/-! Weighted control on all already removed gradient directions and localized tests. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}


theorem Flat.star (h : Flat S u) (A : ι → ℝ) : ScalarOn (starG A) S (weight u) := by
  intro x hx
  refine ⟨u x,?_⟩
  set v := starG A x
  suffices hh : ∀ p, dot p (weight u v - u x • v) = 0 from
    sub_eq_zero.mp (by simpa only [dot_self,sq_eq_zero_iff,norm_eq_zero] using hh (weight u v - u x • v))
  intro p
  rw [map_sub,map_smul,weight_sym,dot_swap _ v,dot_swap p v,smul_eq_mul]
  rw [show v = starG A x from rfl,star_dot,star_dot,h.div hx,sub_self]

theorem Flat.commCov (h : Flat S u) (hq : Patch A S l) (p : Wind N) :
    Glaze.cov l (weight u p) = weight u (Glaze.cov l p) :=
  hq.comm (weight_sym _) (h.star _) _

theorem Flat.onCov (h : Flat S u) (hq : Patch A S l) (p : Wind N) :
    ‖weight u (cov l p)‖ ≤ ‖weight u p‖ := hq.contract (weight_sym _) (h.star _) _

theorem Flat.onCap (h : Flat S u) (hq : Patch A S l) (p : Wind N) :
    ‖weight u (cap l p)‖ ≤ ‖weight u p‖ := by
  rw [cap_apply,map_sub,← h.commCov hq]
  exact hq.frame.cap_bound _

def Cut (S T : Finset (Point N)) := Flat S (fun x => if x ∈ T then 1 else 0)

theorem Cut.contract (h : Cut S T) (hq : Patch A S l) (p : Wind N) :
    part T (cov l p) ≤ part T p := by
  rw [← trim_norm,← trim_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (Flat.onCov h hq p) _

end Exciton.Boreas
