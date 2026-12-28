module

public import Exciton.EchoGate

/-! A four-partition comparison with no size restriction on the distant change. -/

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

open Filter Topology
variable {Y Y' : ℕ → Finset I → ℂ} {z w : ℂ}

variable {W' : Finset I → ℂ} {k : ℕ} {R : ℕ → I → Prop}

variable [Fintype I] {V V' : Finset I → ℂ}

theorem Local.only_here (h : Local G W D ε)
    (hl : ∀ S, Disjoint J S → W S = W' S) :
    sumAt W' univ/sumAt W univ = gate W' J Jᶜ/gate W J Jᶜ := by
  have hh : sumAt W Jᶜ = sumAt W' Jᶜ := by
    simp only [sumAt,subtotal,empty_union]
    exact sum_congr rfl fun S hS => hl S (disjoint_compl_right.mono_right (mem_powerset.mp hS))
  rw [gate,gate,union_compl,← hh,div_div_div_cancel_right₀ (h.never _)]

theorem Local.cross (h : Local G W D ε) (h' : Local G W' D ε)
    (g : Local G V D ε) (g' : Local G V' D ε)
    (he : ε*2^D ≤ 1/256) (hR : Buffer G R) (ht : ∀ i ∈ J, R k i) (hc : J.card ≤ 10)
    (hw : alike W V R) (hw' : alike W' V' R)
    (hl : ∀ S, Disjoint J S → W S = W' S) (hl' : ∀ S, Disjoint J S → V S = V' S) :
    ‖(sumAt W' univ/sumAt W univ)/(sumAt V' univ/sumAt V univ)-1‖ ≤
      160*(fade k*(ε*2^D)) := by
  have hp := h.nonneg
  rw [h.only_here hl,g.only_here hl',div_div_div_comm]
  refine (compare_near (h'.gates g' he hR hw' disjoint_compl_right ht hc)
    (h.gates g he hR hw disjoint_compl_right ht hc) (gate_budget hc he (by positivity) k)).trans ?_
  have hc' : (J.card:ℝ) ≤ 10 := by exact_mod_cast hc
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (fade_nonneg _) (by positivity))

variable {Y₀ Y₁ : ℕ → Finset I → ℂ} {u v : ℂ}

theorem Stable.cross (h : Stable G Y D ε z) (h' : Stable G Y' D ε w)
    (g : Stable G Y₀ D ε u) (g' : Stable G Y₁ D ε v)
    (he : ε*2^D ≤ 1/256) (hR : Buffer G R) (ht : ∀ i ∈ J, R k i) (hc : J.card ≤ 10)
    (hw : ∀ n, alike (Y n) (Y₀ n) R) (hw' : ∀ n, alike (Y' n) (Y₁ n) R)
    (hl : ∀ n S, Disjoint J S → Y n S = Y' n S)
    (hl' : ∀ n S, Disjoint J S → Y₀ n S = Y₁ n S) :
    ‖(w/z)/(v/u)-1‖ ≤ 160*(fade k*(ε*2^D)) := by
  refine le_of_tendsto ((((h'.lim.div h.lim h.live).div (g'.lim.div g.lim g.live)
    (div_ne_zero g'.live g.live)).sub_const 1).norm) ?_
  filter_upwards [h.loc,h'.loc,g.loc,g'.loc] with n hn hn' fn fn'
  exact hn.cross hn' fn fn' he hR ht hc (hw n) (hw' n) (hl n) (hl' n)

end Knots

end Exciton
