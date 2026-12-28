module

public import Exciton.BorealMultiply
public import Exciton.BorealFlat

/-! Projecting out site gradients is exactly imposing the local divergence equations. -/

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


def starG (A : ι → ℝ) (x : Point N) := grad A (fun y => if y = x then 1 else 0)

abbrev Patch (A : ι → ℝ) (S : Finset (Point N)) (l : List (Wind N)) :=
  Sheet (starG A) S l

theorem star_dot (A : ι → ℝ) (x : Point N) (p : Wind N) :
    dot (starG A x) p = divg A p x := by simp [starG,grad_dot]

theorem no_div (q : Patch A S l) (p : Wind N) (x : Point N) (hx : x ∈ S) :
    divg A (cap l p) x = 0 := by rw [← star_dot]; exact q.orth _ _ hx

theorem out_div (q : Patch A S l) (p : Wind N) (x : Point N) (hx : x ∈ S) :
    divg A (cov l p) x = divg A p x := by rw [← star_dot,dot_cov,q.fix _ hx,star_dot]

theorem cov_zone (q : Patch A S l) (p : Wind N) (T : Finset (Point N)) :
    cov l p ∈ zone A T := q.cov_in (fun j _ => grad_zone A (fun y => if y = j then 1 else 0) T) _

theorem cap_still (q : Patch A S l) (hp : p ∈ zone A S) : cap l p ∈ still A S :=
  fun x hx => ⟨(hp x hx).sub (cov_zone q p S x hx),no_div q p x hx⟩

theorem patch_member (q : Patch A S l) (hp : p ∈ l) (T : Finset (Point N)) :
    p ∈ zone A T := q.span _ (fun j _ => grad_zone A (fun y => if y = j then 1 else 0) T) p hp

theorem projected_fix (q : Patch A S l) (hp : p ∈ zone A S) :
    projected A S (cap l p) = cap l p := screen_fix (cap_still q hp)

theorem patch_next (q : Patch A S l) (hf : Frame (l++b)) (hp : p ∈ b)
    (hz : p ∈ zone A S) : projected A S p = p := by
  simpa only [hf.cross hp] using projected_fix q hz

end Exciton.Boreas
