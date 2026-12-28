module

public import Exciton.FanPrepared

/-! Explicit choice of a common cell size before the physical interaction and an entire temperature interval. -/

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

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x y : ι} (h : x ≠ y)
variable {B K : ℝ}

theorem choose_scale (H₁ : ℝ) (_hK : 0 < K) :
    ∃ s : ℕ, 8 ≤ s ∧ 1352*H₁ ≤ s ∧
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b → K ≤ b/(1024*s) := by
  obtain ⟨s,hs⟩ := exists_nat_gt (max (1352*H₁) 8)
  have hl : 8 ≤ s := by exact_mod_cast (le_max_right _ _).trans hs.le
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  refine ⟨s,hl,(le_max_left _ _).trans hs.le,max 1 (K*(1024*s)),le_max_left ..,fun b hb => ?_⟩
  exact (le_div_iff₀ (by positivity)).mpr ((le_max_right ..).trans hb)

set_option synthInstance.maxSize 512 in
include h in
theorem interval (ht : 0 < t) (hd : Fintype.card ι ≤ 3) (hK : 0 < K) (hB : 1 < B) (H₁ : ℝ) :
    ∃ s : ℕ, ∃ _h : NeZero s, 8 ≤ s ∧ ∃ b₀ : ℝ, 1 ≤ b₀ ∧ b₀ < B*b₀ ∧
      (∀ b ∈ Set.Icc b₀ (B*b₀), K ≤ b/(1024*s)) ∧
      ∀ H₀ : ℝ, 0 < H₀ → H₀ ≤ H₁ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∃ δ : ℝ, 0 < δ ∧
      ∀ U : ℝ, ∀ hu : 0 < U, U ≤ δ →
      (axes h).SingleCost s r t U ∧ (axes h).Exchange s r ht hu ∧ (axes h).Ports s r ht hu ∧
      ∀ b ∈ Set.Icc b₀ (B*b₀), ∀ F ∈ Set.Icc H₀ H₁,
      (axes h).Field s r ht hu b F ε ∧ (axes h).Coefficients s r ht hu b F := by
  obtain ⟨s,hs,hS,b₀,hb,hc⟩ := choose_scale H₁ hK
  let : NeZero s := ⟨by omega⟩
  have hp := zero_lt_one.trans_le hb
  refine ⟨s,inferInstance,hs,b₀,hb,lt_mul_of_one_lt_left hp hB,fun b h => hc b h.1,
    fun H₀ hH _ ε he => ?_⟩
  filter_upwards [choose_tree h ht hs hd hp (B*b₀) H₀ H₁ he] with r hr hR
  obtain ⟨δ,hδ,hU⟩ := hr
  refine ⟨δ,hδ,fun U hu hm => ?_⟩
  obtain ⟨ha,hj,hl,hf⟩ := hU U hu hm
  exact ⟨ha,hj,hl,fun b hb F hF => hf b F ⟨hp,hb.1,hb.2,hH,hF.1,hF.2,hS⟩⟩

end Fan

end Grove

end Exciton
