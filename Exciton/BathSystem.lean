module

public import Exciton.BathChange

/-! The conditional Poisson equation, normalized by adding the mean. -/

@[expose] public section
noncomputable section
open Finset Function
namespace Exciton.Bath
set_option backward.isDefEq.respectTransparency false

variable {I T : Type} [DecidableEq I] [Fintype T] [Nonempty T]
    {p f g : (I → T) → ℝ} {i j : I} {x y : I → T} {a b : T} {d : ℝ}


variable [Fintype I] {C : I → I → ℝ}

omit [Nonempty T] in
def system (p : (I → T) → ℝ) : ((I → T) → ℝ) →ₗ[ℝ] ((I → T) → ℝ) where
  toFun f x := avg p f + ∑ i, (f x - resample p i f x)
  map_add' f g := by
    funext x
    simp only [avg,Pi.add_apply,resample,mul_add,sum_add_distrib]
    rw [← add_add_add_comm]
    congr 1
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  map_smul' c f := by
    funext x
    simp only [avg,Pi.smul_apply,smul_eq_mul,resample,RingHom.id_apply,
      mul_add,mul_sum,mul_sub]
    simp only [mul_left_comm c]

omit [Nonempty T] in
theorem system_apply (p f : (I → T) → ℝ) (x : I → T) :
    system p f x = avg p f + ∑ i, (f x - resample p i f x) := rfl

theorem Influence.osc_system (hc : Influence p C) (f : (I → T) → ℝ) (j : I) :
    osc f j ≤ osc (system p f) j + ∑ i, C j i * osc f i := by
  obtain ⟨x,b,he⟩ := osc_max f j
  let y := update x j b
  have hs : (Fintype.card I:ℝ) * (f x - f y) = system p f x - system p f y +
      ∑ i, (resample p i f x - resample p i f y) := by
    simp only [system_apply,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring
  have hb : (Fintype.card I:ℝ) * osc f j ≤ osc (system p f) j +
      ∑ i, ((osc f j - (if i = j then osc f j else 0)) + C j i * osc f i) := by
    rw [he,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)),← abs_mul,hs]
    refine (abs_add_le _ _).trans (add_le_add (le_osc ..) ?_)
    rw [← he]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hc.cost i j f x b)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true] at hb
  linarith only [hb]

theorem Law.mean (h : Law p) (f : (I → T) → ℝ) :
    avg p (system p f) = avg p f := by
  unfold avg
  simp only [system_apply,mul_add,sum_add_distrib,← sum_mul,h.norm,one_mul,mul_sum]
  rw [sum_comm]
  have he (i : I) : (∑ x, p x * (f x - resample p i f x)) = 0 := by
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (stationary h i f).symm
  simp only [he,sum_const_zero,add_zero,avg]

theorem Law.covar_system (h : Law p) (f g : (I → T) → ℝ) :
    |covar p (system p f) g| ≤ ∑ i, osc f i * osc g i := by
  rw [covar,h.mean]
  have he : avg p (fun x => system p f x * g x) = avg p f * avg p g +
      ∑ i, avg p (fun x => (f x-resample p i f x) * g x) := by
    change (∑ x, p x * (system p f x * g x)) = _
    simp only [system_apply,add_mul,sum_mul,mul_add,sum_add_distrib,mul_sum]
    rw [sum_comm (f:=fun x i => p x * ((f x - resample p i f x) * g x))]
    congr 1
    rw [show avg p g = ∑ x, p x * g x by rfl,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [he,add_sub_cancel_left]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h.pair i f g)

end Exciton.Bath
