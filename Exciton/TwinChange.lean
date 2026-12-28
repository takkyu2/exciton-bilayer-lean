module

public import Exciton.TwinPrice

/-! Local analytic transport of two heat factors. The common projection allows different sources off its range. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Ribbon

open Embed Cold Virtual Magnet Circuit Thermal Cascade
open scoped ComplexOrder MatrixOrder ComplexConjugate
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C H S : Mat I} {k n m : ℕ} {b c u v τ : ℝ}
variable {D X Y P R : Mat I} {t r a : ℝ}

open Expansion

def changeHeat (G L : ℂ → Mat I) (s : ℝ) (z : ℂ) :=
  actBy (L z) (exp (s • G z))

structure Connects (X Y P : Mat I) (t r b : ℝ) : Prop where
  path : ∃ G L : ℂ → Mat I, Differentiable ℂ G ∧ Differentiable ℂ L ∧
    (∀ s, changeHeat G L s 0 * P = exp (s • Y) * P) ∧
    (∀ s, changeHeat G L s t * P = exp (s • X) * P) ∧
    (∀ z, ‖z‖ ≤ r+r → (exp (symmPart (G z))).trace.re ≤ b ∧ ‖L z‖ ≤ 1)

theorem change_diff {G L : ℂ → Mat I} (hg : Differentiable ℂ G)
    (hl : Differentiable ℂ L) (s : ℝ) : Differentiable ℂ (changeHeat G L s) :=
  ((diff_exp.comp hl).mul (diff_exp.comp (hg.const_smul s))).mul (diff_exp.comp hl.neg)

def twins (A B P C D : Mat I) (u : ℝ) :=
  (exp ((1-u) • A) * P * C * (exp (u • B) * P) * D).trace

theorem twin_change [Nonempty I] (he : n = k+k) (hk : 0 < k)
    (hp : Cut P) (hc : ‖C‖ ≤ 1) (hd : ‖D‖ ≤ 1) (hr : 0 < r) (ht : |t| ≤ r)
    (ha : Connects A X P t r b) (hb : Connects B Y P t r b) :
    ‖twins A B P C D (dt n) - twins X Y P C D (dt n)‖ ≤ 81*b/r*|t| := by
  obtain ⟨G,L,hg,hl,h₀,h₁,h₂⟩ := ha.path
  obtain ⟨J,M,hj,hm,h₃,h₄,h₅⟩ := hb.path
  let f : ℂ → ℂ := fun z =>
    (changeHeat G L (1-dt n) z * P * C * (changeHeat J M (dt n) z * P) * D).trace
  have hf : Differentiable ℂ f :=
    (traceLinearMap I ℂ ℂ).toContinuousLinearMap.differentiable.comp
      (((((change_diff hg hl _).mul_const P).mul_const C).mul
        ((change_diff hj hm _).mul_const P)).mul_const D)
  have hh (z : ℂ) (hz : ‖z‖ ≤ r+r) : ‖f z‖ ≤ 81*b := by
    have hh := twin_bound he hk (h₂ z hz).1 (h₅ z hz).1
      ((norm_mul_le P C).trans ((mul_le_of_le_one_left (norm_nonneg _) hp.norm_le).trans hc))
      ((norm_mul_le P D).trans ((mul_le_of_le_one_left (norm_nonneg _) hp.norm_le).trans hd))
      (h₂ z hz).2 (h₅ z hz).2
    simpa only [f,changeHeat,Matrix.mul_assoc] using hh
  have hi := compare_points hf hr hh ht
  simpa only [f,h₀,h₁,h₃,h₄,twins] using hi

end Ribbon

end Exciton
