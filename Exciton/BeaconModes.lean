module

public import Exciton.MeltSpec
public import Exciton.MoveEnd

/-! The matrix of two-point functions is Hermitian on the whole physical lattice. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]


variable {X : Type} [Fintype X] [DecidableEq X]

theorem hermitian_pairs {E : Type} [Fintype E] {b : Net X E} {m : ℕ} {U β : ℝ}
    (hb : Proper b) (hm : m ≤ Fintype.card X) (hu : 0 ≤ U) (hβ : 0 ≤ β) :
    (Matrix.of (G b m U β 0)).IsHermitian := by
  ext x y
  rw [conjTranspose_apply,of_apply,of_apply,Complex.star_def]
  exact Complex.ext (by rw [Complex.conj_re,Spread.G_symmetric])
    (by rw [Complex.conj_im,(G_real hb hm hu hβ 0 _ _).1,(G_real hb hm hu hβ 0 _ _).1,neg_zero])

end Torus


end Exciton
