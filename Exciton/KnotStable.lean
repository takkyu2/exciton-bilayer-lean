module

public import Exciton.KnotSafe

/-! Carrying the pointwise zero-free estimates and sensitivity to a product-formula limit. -/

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
variable [Fintype I] {Y Y' : ℕ → Finset I → ℂ} {z w : ℂ}

structure Stable (G : I → Finset I) (Y : ℕ → Finset I → ℂ) (D : ℕ) (ε : ℝ)
    (z : ℂ) : Prop where
  loc : ∀ᶠ n in atTop, Local G (Y n) D ε
  lim : Tendsto (fun n => sumAt (Y n) univ) atTop (𝓝 z)

namespace Stable
variable (h : Stable G Y D ε z)
include h

theorem bounds :
    (1-ε*2^D)^Fintype.card I ≤ ‖z‖ ∧ ‖z‖ ≤ (1+ε*2^D)^Fintype.card I := by
  rw [← card_univ]
  exact ⟨ge_of_tendsto h.lim.norm (h.loc.mono fun n he => (he.sandwich univ).1),
    le_of_tendsto h.lim.norm (h.loc.mono fun n he => (he.sandwich univ).2)⟩

theorem live : z ≠ 0 := by
  obtain ⟨n,hn⟩ := h.loc.exists
  exact norm_pos_iff.mp ((pow_pos (by linarith [hn.small]) _).trans_le h.bounds.1)

theorem change_one (h' : Stable G Y' D ε w) (i : I)
    (hc : ∀ n S, i ∉ S → Y n S = Y' n S) : ‖w/z-1‖ ≤ 3*(ε*2^D) := by
  refine le_of_tendsto (((h'.lim.div h.lim h.live).sub_const 1).norm) ?_
  filter_upwards [h.loc,h'.loc] with n hn hn'
  have hh := hn.sensitivity hn' (notMem_erase i univ)
    (fun S hs => hc n S (fun hi => notMem_erase i univ (hs hi)))
  rw [insert_erase (mem_univ _)] at hh
  exact hh

end Stable

end Knots

end Exciton
