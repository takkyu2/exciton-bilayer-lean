module

public import Exciton.MicaRecord

/-! Read a marked observable under the actual finite sum of translated measures. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {I : Type} [Fintype I] [Nonempty I] {U : I → E → ℝ} {G : I → E → E}
    {J : I → E → E →ₗ[ℝ] E} {ρ : I → ℝ} {q : I → E} {R : I → E → ℝ} {P : I → E → E}

def observed (f r : E → ℝ) (x : E) := shell f x * r x

theorem shell_vote (hx : L x = x) (f r : E → ℝ) (q : I → E) (ρ : I → ℝ) :
    observed (fee (shiftedU L f q ρ)) (elect L f r q ρ) x =
      addFields q ρ (observed f r) x := by
  rw [observed,shell,sub_eq_add_neg,Real.exp_add,fee_exact,elect,ballot,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [freq,moveTest,hx,observed,mul_assoc,← mul_assoc (pay ..),
    mul_div_cancel₀ _ (pay_pos ..).ne',← mul_assoc,← Real.exp_add,← sub_eq_add_neg,
    shiftedU]
  rw [← mul_assoc (Real.exp (-ρ i)),← shift_shell hx f (q i) (ρ i)]
  rfl

theorem Frame.vote [FiniteDimensional ℝ E] (hl : Frame l) (j : Jet f g H D) (hd : D ≤ 1/16)
    (hr : Quiet r) (hb : ∀ a ∈ l, B a = a) (q : I → E) (ρ : I → ℝ)
    (hx : L (cap l (B x)) = cap l (B x)) :
    pool l (addFields q ρ (observed f r ∘ B)) x =
      observed (fee (shiftedU L (sweep l f) (cap l ∘ B ∘ q) ρ))
        (elect L (sweep l f) (examine l f r) (cap l ∘ B ∘ q) ρ) (cap l (B x)) := by
  obtain ⟨h₁,h₂⟩ := hl.observe j hd hr
  change Admits l (observed f r) at h₁
  change ∀ z, pool l (observed f r) z = observed (sweep l f) (examine l f r) (cap l z) at h₂
  rw [shell_vote hx,addFields_pre]
  refine (pool_cap hb (addFields (B ∘ q) ρ (observed f r)) x).trans ?_
  rw [(h₁.fields _ _).2]
  simp only [addFields,h₂,map_add,Function.comp_apply]

end Exciton.Glaze
