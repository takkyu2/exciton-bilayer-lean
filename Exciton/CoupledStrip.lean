module

public import Exciton.CoupledRms

/-! A strip estimate allowing linear losses in the imaginary times on both boundaries. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Filter Topology Set
variable {f : ℂ → ℂ} {M b t C : ℝ}

theorem denominator {z : ℂ} (hz : 0 ≤ z.re) :
    1 ≤ ‖z+1‖ ∧ |z.im| ≤ ‖z+1‖ := by
  exact ⟨le_trans (by simpa using hz : 1 ≤ (z+1).re) (Complex.re_le_norm _),
    by simpa using Complex.abs_im_le_norm (z+1)⟩

theorem strip (hd : Differentiable ℂ f)
    (hM : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖f z‖ ≤ M)
    (hb : 0 ≤ b)
    (hB : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → ‖f z‖ ≤ b*(1 + 2*|z.im|))
    (ht : 0 ≤ t) (ht' : t ≤ 1) : ‖f t‖ ≤ 6*b := by
  let h := fun z : ℂ => f z / (z+1)
  have h₀ {z : ℂ} (hz : 0 ≤ z.re) : 0 < ‖z+1‖ := one_pos.trans_le (denominator hz).1
  have hc : DiffContOnCl ℂ h (Complex.re ⁻¹' Ioo 0 1) := by
    have hh : DifferentiableOn ℂ h (Complex.re ⁻¹' Ici 0) := by
      exact hd.differentiableOn.div (by fun_prop) (fun z hz => norm_pos_iff.mp (h₀ hz))
    have hs : closure (Complex.re ⁻¹' Ioo 0 1) ⊆ Complex.re ⁻¹' Ici 0 :=
      closure_minimal (fun _ hz => hz.1.le) (isClosed_Ici.preimage Complex.continuous_re)
    exact ⟨hh.mono (subset_closure.trans hs),hh.continuousOn.mono hs⟩
  obtain ⟨M,hM⟩ := hM
  have he (z : ℂ) (hz : z.re=0 ∨ z.re=1) : ‖h z‖ ≤ 3*b := by
    have hp : 0 ≤ z.re := by rcases hz with he|he <;> linarith
    unfold h
    rw [norm_div,div_le_iff₀ (h₀ hp)]
    exact (hB z hz).trans (by
      have hh := denominator hp
      nlinarith [mul_le_mul_of_nonneg_left hh.1 hb,mul_le_mul_of_nonneg_left hh.2 hb])
  have hi : ‖h t‖ ≤ 3*b := by
    apply PhragmenLindelof.vertical_strip (a:=0) (b:=1) hc _
      (fun z hz => he z (.inl hz)) (fun z hz => he z (.inr hz)) ht ht'
    refine ⟨0,by positivity,0,Asymptotics.isBigO_iff.mpr ⟨M,?_⟩⟩
    filter_upwards [Filter.Eventually.filter_mono inf_le_right
      (Filter.eventually_principal.mpr (fun z (hz : z ∈ Complex.re ⁻¹' Ioo 0 1) => hz))]
        with z hz
    have hz' : z ∈ Complex.re ⁻¹' Ioo 0 1 := hz
    simp only [h,norm_div,zero_mul,Real.exp_zero,norm_one,mul_one]
    exact (div_le_self (norm_nonneg _) (denominator hz'.1.le).1).trans
      (hM z hz'.1.le hz'.2.le)
  change ‖f t / ((t:ℂ)+1)‖ ≤ _ at hi
  rw [norm_div,div_le_iff₀ (h₀ ht),← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hi
  nlinarith

end Coupled

end Exciton
