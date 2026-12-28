module

public import Exciton.Sea
public import Exciton.GuardSum

/-! A quadratic remainder bound relative to the exact degenerate first-order compression. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}


variable {c : ℝ}

theorem mixed_remainder (h : Well A P γ) (hb : B.IsHermitian) (hc : 0 < c)
    (hn : 3*‖B‖ ≤ c*(γ/2)) (hu : |c*U| ≤ 1) :
    -((γ/2) • (1-P) + (γ/2*c^2*U^2) • (1:Mat I)) ≤ U • (B-P*B*P) := by
  have hp := h.cut
  have hx := hp.mixed_norm hu (le_refl ‖B‖)
  have ht := ((Guard.norm (hx.trans hn)).scale c⁻¹).sandwich (hp.screen_adj (c*U))
  rw [abs_of_pos (inv_pos.mpr hc),smul_smul,inv_mul_cancel_left₀ hc.ne',
    Matrix.mul_smul,Matrix.smul_mul,hp.screen_mix,smul_smul,inv_mul_cancel_left₀ hc.ne',
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hp.screen_square,smul_add,smul_smul,mul_pow,← mul_assoc] at ht
  have he : (U • (B-P*B*P)).IsHermitian := by
    simp only [IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_mul,hb.eq,hp.adj.eq,
      star_trivial,Matrix.mul_assoc]
  have hl := ht.lower
  rw [symm_self he] at hl
  exact (neg_le_neg (add_le_add le_rfl (smul_le_smul_of_nonneg_left hp.le
    (by have := h.pos; positivity)))).trans hl

theorem first_order (h : Well A P γ) (hb : B.IsHermitian) (hc : 0 < c)
    (hn : 3*‖B‖ ≤ c*(γ/2)) (hu : |c*U| ≤ 1) :
    (γ/2) • (1-P) + U • (P*B*P) - (γ/2*c^2*U^2) • (1:Mat I) ≤ A + U • B := by
  have ht := add_le_add (add_le_add h.gap (mixed_remainder h hb hc hn hu))
    (le_refl (U • (P*B*P)))
  convert ht using 1 <;> module

theorem first_lower (h : Well A P γ) (hb : B.IsHermitian) (hc : 0 < c)
    (hn : 3*‖B‖ ≤ c*(γ/2)) (hu : |c*U| ≤ 1) (hu' : 0 ≤ U) (hp : 0 ≤ P*B*P) :
    (γ/2) • (1-P) - (γ/2*c^2*U^2) • (1:Mat I) ≤ A + U • B :=
  (sub_le_sub (le_add_of_nonneg_right (smul_nonneg hu' hp)) le_rfl).trans
    (first_order h hb hc hn hu)

end Fermi

end Exciton
