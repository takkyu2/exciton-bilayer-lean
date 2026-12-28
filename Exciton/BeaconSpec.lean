module

public import Exciton.MeltSpec

/-! Restrict the common window of the complete phase theorem to an interior interval. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

variable {w : Edge P → ℝ} {U v ω δ B b c j k α η g ω₀ δ₀ : ℝ}

theorem PhaseWindow.shrink (h : PhaseWindow P w U v ω₀ δ₀ B b c j k α η g)
    (ho : ω₀ ≤ ω) (hd : δ₀ ≤ δ) : PhaseWindow P w U v ω δ B b c j k α η g := by
  obtain ⟨l₀,h⟩ := h
  refine ⟨l₀,fun l hl inst he m hm hy => h l hl he m hm ⟨?_,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans hy.1
  exact hy.2.trans (mul_le_mul_of_nonneg_right (by linarith only [ho]) (Nat.cast_nonneg _))

end Torus


end Exciton
