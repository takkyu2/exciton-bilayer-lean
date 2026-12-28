module

public import Exciton.SquallGrid
public import Exciton.SquallSum

/-! A residual energy margin relative to the weight and a shifted winding lattice. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {I J : Type} [Fintype I] [Fintype J] {o : I}
    {r : I × (J → ℤ) → E} {b : I → ℝ} {θ : I → J → ℝ} {c₀ : I → J → ℤ}


structure Gap (o : I) (r : I × (J → ℤ) → E) (b : I → ℝ) (θ : I → J → ℝ) : Prop where
  zero : r (o,0) = 0
  init : b o = 0
  angle : θ o = 0
  main : ∀ w, 256 * (∑ i, (w i:ℝ)^2) ≤ ‖r (o,w)‖^2 / 8
  extra : ∀ i, i ≠ o → ∀ w, b i + 32 + 4 * (∑ j, (θ i j+(w j:ℝ))^2) ≤ ‖r (i,w)‖^2 / 8

def Far (o : I) (r : I × (J → ℤ) → E) (b : I → ℝ) (c₀ : I → J → ℤ) :=
  c₀ o = 0 ∧ ∀ z : I × (J → ℤ), z ≠ (o,0) →
    b z.1 + 32 + (travel (z.2 - c₀ z.1):ℝ) ≤ ‖r z‖^2/8

omit [Fintype I] [InnerProductSpace ℝ E] in
theorem Gap.far (h : Gap o r b θ) : ∃ c₀, Far o r b c₀ := by
  choose c hc using (fun i j => nearest (θ i j))
  have he : c o = 0 := by
    funext j
    have ht := hc o j
    rw [h.angle,Pi.zero_apply,zero_add,abs_le] at ht
    have h₁ : (-1:ℝ) < c o j := by linarith
    have h₂ : (c o j:ℝ) < 1 := by linarith
    have hn : (-1:ℤ) < c o j := by exact_mod_cast h₁
    have hk : c o j < 1 := by exact_mod_cast h₂
    exact show c o j = 0 by omega
  refine ⟨c,he,?_⟩
  rintro ⟨i,w⟩ hz
  have ht := travel_sq _ _ w (hc i)
  dsimp only
  by_cases hi : i = o
  · subst i
    have hw : w ≠ 0 := fun hw => hz (by rw [hw])
    have hp : 1 ≤ (travel w:ℝ) := by exact_mod_cast travel_one hw
    rw [h.init,he,sub_zero]
    simp only [he,h.angle,Pi.zero_apply,zero_add,sub_zero] at ht
    linarith only [ht,h.main w,hp]
  linarith only [ht,h.extra i hi w]

omit [Fintype I] [InnerProductSpace ℝ E] in
theorem Gap.weak (h : Gap o r b θ) (hf : Far o r b c₀) (z : I × (J → ℤ)) :
    b z.1 + (travel (z.2 - c₀ z.1):ℝ) ≤ ‖r z‖^2/8 := by
  by_cases hz : z = (o,0)
  · subst z
    simp [h.init,hf.1,h.zero,travel]
  linarith only [hf.2 z hz]

omit [InnerProductSpace ℝ E] in
theorem remnant_bound (x : E) : remnant x ≤ 8 * Real.exp (-(‖x‖^2)/8) := by
  have he := Real.add_one_le_exp (‖x‖^2/8)
  have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(‖x‖^2)/4)).le
  rw [← Real.exp_add,show ‖x‖^2/8 + -(‖x‖^2)/4 = -(‖x‖^2)/8 by ring] at hh
  unfold remnant
  linarith only [hh,Real.exp_pos (-(‖x‖^2)/4)]


end Exciton.Glaze
