module

public import Exciton.BathFlat
public import Exciton.BathSchur

/-! Solve the finite Poisson equation and obtain a weighted covariance inequality. -/

@[expose] public section
noncomputable section
open Finset Function
namespace Exciton.Bath
set_option backward.isDefEq.respectTransparency false

variable {I T : Type} [DecidableEq I] [Fintype T] [Nonempty T]
    {p f g : (I → T) → ℝ} {i j : I} {x y : I → T} {a b : T} {d : ℝ}


variable [Fintype I] {C : I → I → ℝ} {w w' : I → ℝ}

theorem Influence.inverse (hc : Influence p C) (hs : Small C w) (f : (I → T) → ℝ) :
    energy w (osc f) ≤ 4 * energy w (osc (system p f)) :=
  hs.solve (osc_nn f) (hc.osc_system f)

theorem Influence.bijective (hc : Influence p C) (hs : Small C w) :
    Bijective (system p) := by
  suffices ht : Injective (system p) from ⟨ht,LinearMap.injective_iff_surjective.mp ht⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f hf
  have he := hc.inverse hs f
  rw [hf] at he
  simp only [energy,osc_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero] at he
  refine hc.toLaw.unique f hf fun i => ?_
  have hi := (single_le_sum (f:=fun j => (w j * osc f j)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)).trans he
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))).resolve_left
    (hs.pos i).ne'

theorem Influence.cov_sq (hc : Influence p C) (hs : Small C w)
    (hw : ∀ i, w i * w' i = 1) (f g : (I → T) → ℝ) :
    covar p f g ^ 2 ≤ 4 * energy w (osc f) * energy w' (osc g) := by
  obtain ⟨k,rfl⟩ := (hc.bijective hs).2 f
  have ht := hc.toLaw.covar_system k g
  have he (i : I) :
      (w i * osc k i) * (w' i * osc g i) = osc k i * osc g i := by
    rw [mul_mul_mul_comm,hw,one_mul]
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun i => w i * osc k i) (fun i => w' i * osc g i)
  simp only [he] at hh
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans (hh.trans
    (mul_le_mul_of_nonneg_right (hc.inverse hs k) (sum_nonneg fun _ _ => sq_nonneg _)))

theorem Influence.cov_bound {u v : ℝ} (hc : Influence p C) (hs : Small C w)
    (hw : ∀ i, w i * w' i = 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : energy w (osc f) ≤ u^2) (hg : energy w' (osc g) ≤ v^2) :
    |covar p f g| ≤ 2 * u * v := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact (hc.cov_sq hs hw f g).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hf (by norm_num)) hg (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity))

end Exciton.Bath
