module

public import Exciton.Walk

/-! Rescale once, with no constant loss at subsequent steps. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak
variable {X : Type} [DecidableEq X] [Fintype X] {m : ℕ} {x y z v : X}
open Cold
variable {E : Type} [Fintype E] {g : Net X E} {U β r a h : ℝ} {d : ℕ}

def share (g : Net X E) (m : ℕ) (U β L : ℝ) (x y : X) := (G g m U β 0 x y).re / L^2

theorem physical_transport (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hs : Sparse g univ d) (hw : ∀ i, |g.amp i| ≤ a) (ha : 0 ≤ a)
    (hh : 0 < h) (hl : ∀ i, h ≤ g.amp i)
    (hu : 0 < U) (hr : 0 < r) (hb : r ≤ β) :
    Transport g (share g m U β (localFactor r U a h d)) := by
  let L := localFactor r U a h d
  have hL : 1 ≤ L := localFactor_ge hr hu ha _ _
  have hLp : 0 < L := by linarith
  have hn (x y) := (G_real hg hm hu.le (hr.le.trans hb) 0 x y).2
  constructor
  · rintro x v ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (hg e).symm
    exact hg e
  · intro x y
    refine ⟨div_nonneg (hn ..) (sq_nonneg _),?_⟩
    apply div_le_one_of_le₀ _ (sq_nonneg _)
    exact (Complex.re_le_norm _).trans
      ((G_le_one g hm U β 0 x y).trans (one_le_pow₀ hL))
  · exact fun x y => congrArg (· / L^2) (G_symmetric g m U β x y)
  intro x y v he hy
  have ht := edge_move hg hm hs hw ha hh hl hu hr hb he hy
  let t := (G g m U β 0 x y).re ^ (1/16:ℝ)
  have ht' : t^16 = (G g m U β 0 x y).re := by
    unfold t
    rw [← Real.rpow_mul_natCast (hn x y)]
    norm_num
  have hl' : (G g m U β 0 v y).re / L^2 ≤ t/L := by
    rw [div_le_div_iff₀ (by positivity) hLp]
    exact (mul_le_mul_of_nonneg_right ht hLp.le).trans_eq (by change L*t*L = _; ring)
  apply (pow_le_pow_left₀ (div_nonneg (hn _ _) (sq_nonneg _)) hl' 16).trans
  rw [div_pow,ht']
  exact div_le_div_of_nonneg_left (hn ..) (by positivity)
    (pow_le_pow_right₀ hL (by decide : 2 ≤ 16))


end Spread

end Exciton
