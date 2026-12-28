module

public import Exciton.MeltSpec
public import Exciton.MatchBox

/-! The rational sector belongs to the common window on every large common box. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]


variable {w : Edge P → ℝ} {U v ω δ B b c j ω₀ δ₀ : ℝ} {p q : ℕ} [NeZero q]

theorem BrightWindow.shrink (h : BrightWindow P w U v ω₀ δ₀ B b c j)
    (ho : ω₀ ≤ ω) (hd : δ₀ ≤ δ) : BrightWindow P w U v ω δ B b c j := by
  obtain ⟨l₀,h⟩ := h
  refine ⟨l₀,fun l hl inst he m hm hy => h l hl he m hm ⟨?_,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans hy.1
  exact hy.2.trans (mul_le_mul_of_nonneg_right (by linarith only [ho]) (Nat.cast_nonneg _))

theorem BrightWindow.matched (h : BrightWindow P w U v ω δ B b c j)
    (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q) (hd : 2 ≤ Fintype.card ι) (hd' : Fintype.card ι ≤ 3) (a : ι)
    (hv : 0 < v) (hvc : v ≤ insulatorCutoff q) (hu : 0 < U) (huc : U ≤ Cold.scale)
    (hs : skew p q ∈ Set.Icc δ (1-2*ω)) : CommonBright P w a p q U v B b c j := by
  obtain ⟨l₀,h⟩ := h
  obtain ⟨j₀,hj⟩ := common_dark hp hpq ha hd hd' a hv hvc hu huc P
  refine ⟨max l₀ j₀,?_⟩
  intro l hl inst S V
  obtain ⟨hl₀,hj₀⟩ := max_le_iff.mp hl
  obtain ⟨m,hm,hmp,hmv,hD⟩ := hj l hj₀
  refine ⟨m,hm,hmp,hmv,hD,h _ (hl₀.trans (Nat.le_mul_of_pos_left _ (NeZero.pos (2*q))))
    (Even.mul_right (Even.mul_right even_two q) l) _ hmv.le ?_⟩
  rw [skew_eq hm]
  exact ⟨mul_le_mul_of_nonneg_right hs.1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_right hs.2 (Nat.cast_nonneg _)⟩

end Torus


end Exciton
