module

public import Exciton.KnotSafe

/-! Restoring the product of the nonzero one-site amplitudes after the deletion estimate. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

open Expansion Census
variable {I : Type} [DecidableEq I] {J K S T : Finset I} {i : I}
    {G : I → Finset I} {W : Finset I → ℂ} {ε : ℝ} {D : ℕ}

variable {b : I → ℂ} {c : I → ℝ}

def unitize (W : Finset I → ℂ) (b : I → ℂ) (J : Finset I) := W J / (∏ i ∈ J, b i)

omit [DecidableEq I] in
theorem scale_size (hb : ∀ i, b i ≠ 0) (hc : ∀ i, c i ≤ ε*‖b i‖)
    (h0 : ∀ i, 0 ≤ c i) (hw : ∀ J, ‖W J‖ ≤ ∏ i ∈ J, c i)
    (J : Finset I) : ‖unitize W b J‖ ≤ ε^J.card := by
  rw [unitize,norm_div,div_le_iff₀ (norm_pos_iff.mpr (prod_ne_zero_iff.mpr (fun i _ => hb i)))]
  apply (hw J).trans
  rw [norm_prod,← prod_const,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => h0 i) (fun i _ => hc i)

theorem scale_local (hb : ∀ i, b i ≠ 0) (hc : ∀ i, c i ≤ ε*‖b i‖)
    (h0 : ∀ i, 0 ≤ c i) (hw : ∀ J, ‖W J‖ ≤ ∏ i ∈ J, c i)
    (he : W ∅ = 1) (hm : ∀ {J S : Finset I}, Disjoint J S → Disjoint (nearby G J) S →
      W (J ∪ S) = W J * W S) (hg : ∀ i, (G i).card ≤ D)
    (hp : 0 ≤ ε) (hs : ε*2^D ≤ 1/4) : Local G (unitize W b) D ε := by
  refine ⟨by simp [unitize,he],?_,hg,scale_size hb hc h0 hw,hp,hs⟩
  intro J S hd hn
  rw [unitize,hm hd hn,prod_union hd,unitize,unitize,div_mul_div_comm]

theorem scale_sum [Fintype I] (W : Finset I → ℂ) (hb : ∀ i, b i ≠ 0) :
    polynomial b W = (∏ i, b i) * sumAt (unitize W b) univ := by
  rw [polynomial,sumAt,subtotal,powerset_univ,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [empty_union,unitize,← prod_mul_prod_compl S b]
  have hn : (∏ i ∈ S, b i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hb i)
  field_simp

end Knots

end Exciton
