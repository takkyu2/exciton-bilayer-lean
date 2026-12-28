module

public import Exciton.SeaTrial
public import Exciton.SeaPerturb

/-! Uniform perturbative bounds for a fixed island and a bounded interval of chemical potentials. -/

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


variable {c r : ℝ}

theorem relative_adj (g : Net X E) (b : ℝ) : (relative g b).IsHermitian := by
  simp [relative,IsHermitian,(onsite_adj X).eq,(bias_adj X).eq]

theorem bounded_relative (g : Net X E) (a : ℝ) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, |b| ≤ a → 3*‖relative g b‖ ≤ c*(γ/2) := by
  let B := onsite X - price g • (1:Mat (Fock X))
  let M := ‖B‖ + |a| * ‖bias X‖
  have hn : 0 ≤ M := by unfold M; positivity
  have hp : 0 < γ/2 := by positivity
  refine ⟨(3*M+1)/(γ/2),by positivity,fun b hb => ?_⟩
  rw [div_mul_cancel₀ _ hp.ne']
  have ht : ‖relative g b‖ ≤ M := by
    apply (norm_sub_le B (b • bias X)).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hb.trans (le_abs_self _)) (norm_nonneg _))
  linarith

def tangent (g : Net X E) (U : ℝ) := baseline g + U * price g

theorem tangent_eq (hg : Proper g) (U b : ℝ) :
    freePart g + U • relative g b =
    atHalf g U - tangent g U • (1:Mat (Fock X)) - (U*b) • bias X := by
  rw [kinetic_exact hg,relative,tangent]
  module

theorem uniform_form (hg : Proper g) (hs : Alternating g L) (ha : 0 < a)
    (hm : MinWeight g a) :
    ∃ δ C r : ℝ, 0 < δ ∧ 0 < C ∧ 0 < r ∧ ∀ U : ℝ, 0 ≤ U → U ≤ δ →
      ∀ b : ℝ, |b| ≤ a/2 →
        r • (1-both g) + (tangent g U - C*U^2) • (1:Mat (Fock X)) + (U*b) • bias X ≤
          atHalf g U := by
  obtain ⟨γ,h⟩ := free_well g
  obtain ⟨c,hc,hn⟩ := bounded_relative g a h.pos
  have hp := h.pos
  refine ⟨1/c,γ/2*c^2,γ/2,by positivity,by positivity,by positivity,fun U hu hu' b hb => ?_⟩
  have hw : |c*U| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),mul_comm]
    exact (le_div_iff₀ hc).mp hu'
  have hv : |2*b| ≤ a := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have ht := first_lower h (relative_adj g b) hc (hn b (by linarith)) hw hu (charge_form hs hm hv)
  rw [tangent_eq hg,le_sub_iff_add_le,le_sub_iff_add_le] at ht
  convert ht using 1
  module

end Fermi

end Exciton
