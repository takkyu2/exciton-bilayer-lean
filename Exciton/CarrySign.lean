module

public import Exciton.CarryUnits
public import Exciton.SpinSign

/-! Diagonal and transfer entries in the same cone, also for a closed shell or an absent edge. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Kraus

open Embed Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y Z E : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E]
    {p : X → Z} {g : Net X E} {U : ℝ} {L : Finset X}

variable {R : Type} [Fintype R] {f : Net Y R} {δ : ℝ} {O' : Finset Y}
    {C : Matrix X Y ℂ}

theorem law_diag (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (hc : Aligned L O' C δ)
    (i : Spins L O') : 0 ≤ -(law h k L O' C δ) i i := by
  have hu := product_gap h hs ((band_lo i.1).trans (band_hi i.1)) k ks
    ((band_lo i.2).trans (band_hi i.2))
  have hp : (green hu.adj).PosSemidef := by
    have he := hu.nonneg.conjTranspose_mul_mul_same (green hu.adj)
    rwa [(green_hermitian _).eq,green_full] at he
  have hh : (perturb C).IsHermitian := by
    rw [← threaded_one]
    exact threaded_adj _ _ (by simp)
  have he := (hp.conjTranspose_mul_mul_same (perturb C)).conjTranspose_mul_mul_same
    (productFrame h k L O')
  rw [hh.eq] at he
  rw [← virtual_compress h hs k ks hc,virtualH,via,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.neg_apply,neg_neg]
  exact he.diag_nonneg

theorem law_sign (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (hc : Aligned L O' C δ)
    (i j : Spins L O') : 0 ≤ -(law h k L O' C δ) i j := by
  by_cases he : i = j
  · subst j; exact law_diag h hs k ks hc _
  by_cases hx : Lᶜ.card < L.card ∧ O'ᶜ.card < O'.card
  · by_cases hn : C = 0
    · subst C
      rw [← virtual_compress h hs k ks hc]
      simp [virtualH,via,perturb,Virtual.bridge,liftField,channel]
    exact (spin_sign h k hx.1 hx.2 hn δ i j he).1
  simp [law,hx,he]

end Kraus

end Exciton
