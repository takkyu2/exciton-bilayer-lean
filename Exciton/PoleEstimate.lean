module

public import Exciton.PoleSystem
public import Exciton.PoleGreen

/-! Convergence of the exact return resolvent, using a charge bound only on the transferred sector. -/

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

variable {W D T S R Y V F : Mat I} {c r ε : ℝ}


variable {Q : Mat I}

theorem scale_equation (h : Well A P γ) (hu : 0 < U)
    (he : pencil A W b U * Y = U • (V * D)) :
    P * correction W b U * Y = P*V*D := by
  have ht := congrArg (P * ·) he
  simp only [pencil,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_assoc,h.start,Matrix.zero_mul,zero_add] at ht
  exact (smul_right_injective _ hu.ne') ht

theorem scaled_limit (ht : Test P W S V T a) (h : Well A P γ) (hw : W.IsHermitian)
    (c : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ > 0, ∀ U : ℝ, 0 < U → U ≤ δ → ∀ b : ℝ, 0 ≤ b → b ≤ c →
      ∀ B : Mat I, ∀ hf : B.IsHermitian, B = pencil A W b U →
      ∀ Q : Mat I, Cut Q → Commute B Q → (U*r) • Q ≤ B →
      ∀ D : Mat I, Cut D → S*D = D → B*D = 0 → Q*(V*D) = V*D →
      ‖U • (D * Vᴴ * green hf * V * D) - a • D‖ < ε := by
  obtain ⟨δ,hδ,hh⟩ := test_small ht h hw c (‖V‖/r) hε
  refine ⟨min δ 1,by positivity,fun U hu hU b hb hb' B hf hB Q hq hc hg D hd hs hj hv => ?_⟩
  let Y := U • (green hf * (V*D))
  have hp := mul_pos hu hr
  have he : B * Y = U • (V*D) := by
    rw [show Y = U • _ from rfl,Matrix.mul_smul,protected_inverse hf hq hp hg hv]
  have hk : Commute (green hf) Q := diagFun_commutes hf _ hc
  have hy : Q*Y = Y := by
    unfold Y
    rw [Matrix.mul_smul,← Matrix.mul_assoc,← hk.eq,Matrix.mul_assoc,hv]
  have hn : ‖Y‖ ≤ ‖V‖ / r := by
    have hl := protected_norm hy hg hp
    rw [he,norm_smul U (V*D),Real.norm_of_nonneg hu.le,mul_assoc] at hl
    rw [le_div_iff₀ hr,mul_comm]
    exact (le_of_mul_le_mul_left hl hu).trans ((norm_mul_le ..).trans
      (mul_le_of_le_one_right (norm_nonneg _) hd.norm_le))
  have hz : (U,b,D,Y) ∈ box I c (‖V‖/r) :=
    ⟨⟨hu.le,(le_min_iff.mp hU).2⟩,⟨hb,hb'⟩,by simpa using hd.norm_le,by simpa using hn⟩
  have hm : pencil A W b U * Y = U • (V*D) := hB ▸ he
  have hx := hh _ hz ⟨hd.adj.eq,hd.square,hs,hB ▸ hj,hm,scale_equation h hu hm⟩
    (le_min_iff.mp hU).1
  simpa only [discrepancy,Y,Matrix.mul_smul,Matrix.mul_assoc] using hx

end Fermi

end Exciton
