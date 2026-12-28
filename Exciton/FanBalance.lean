module

public import Exciton.FanCharge

/-! Common parameters for the angular and number estimates, uniform through an imbalanced filling interval. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {A : Type} [Fintype A] [DecidableEq A]
    {t U a b : ℝ} {s r : ℕ} [NeZero s] [NeZero r]

namespace Fan
variable (D : Fan A) {i j : A} {k : Fin (len s r)} {l : Fin (2*r)}

open Coupled Filter Topology
variable {b₀ b₁ H₀ H₁ F ε : ℝ} {ht : 0 < t} {hu : 0 < U}

variable {T : Type} [Fintype T] {X E : T → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] [∀ i, Fintype (E i)]
    {V ω δ η c K L : ℝ} (α β : ∀ i, E i → X i)
open Reservoir

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x y : ι} (h : x ≠ y)

set_option synthInstance.maxSize 512 in
include h in
theorem balanced_cell (ht : 0 < t) (hd : Fintype.card ι ≤ 3) (hs : 8 ≤ s)
    (hu : 1352*hot ω ≤ s) (hb : 1 ≤ b₀) (b₁ K L : ℝ)
    (hδ : 0 < δ) (hc : 0 ≤ c) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∃ Δ : ℝ, 0 < Δ ∧
    ∀ U : ℝ, ∀ hU : 0 < U, U ≤ Δ →
    (axes h).SingleCost s r t U ∧ (axes h).Exchange s r ht hU ∧ (axes h).Ports s r ht hU ∧
    ∀ b ∈ Set.Icc b₀ b₁, ∀ {T : Type} [Fintype T] {X E : T → Type}
     [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] [∀ i, Fintype (E i)]
     (α β : ∀ i, E i → X i) {V η : ℝ},
     Geometry X E (count (ι × Bool) r) V ω K L → δ ≤ η → η ≤ 1-2*ω →
     ∃ F ∈ Set.Icc (Reservoir.cold b₁ K L δ) (hot ω),
       (axes h).Matched α β s r ht hU b F V η c ε := by
  have hp := zero_lt_one.trans_le hb
  have hl : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
  have hx := full_period K L b₁ (b₁*hot ω) c hc
    (show 0 < b₀*s/1352 by positivity) he
  let : Nonempty ι := ⟨x⟩
  filter_upwards [choose_tree h ht hs hd hp b₁ (Reservoir.cold b₁ K L δ) (hot ω) he,
    (count_increases (A:=ι × Bool)).eventually hx] with r hr hh instR
  obtain ⟨Δ,hΔ,hU⟩ := hr
  refine ⟨Δ,hΔ,fun U hub hM => ?_⟩
  have hk := hU U hub hM
  refine ⟨hk.1,hk.2.1,hk.2.2.1,?_⟩
  intro b hm T _ X E _ _ _ _ α β V η hG hη hu'
  apply (axes h).match_field α β hk _ hu hb hm hG hδ hη hu'
  intro T _ f q b V g v d hcell hw ht
  exact hh hcell hw ht

end Fan

end Grove

end Exciton
