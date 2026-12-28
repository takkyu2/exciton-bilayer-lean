module

public import Exciton.GlazeMoments

/-! Integration by parts for a tilted density on the entire real line. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

open MeasureTheory

variable {p f g h k : ℝ → ℝ} {b : ℝ}

structure Tilt (p f : ℝ → ℝ) : Prop extends Law p where
  derivative : ∀ x, HasDerivAt p (-(p x*f x)) x
  moment : Joint p f (fun t => t)

theorem Joint.plus (hg : Joint p f g) (hh : Joint p f h) :
    Joint p f (fun t => g t+h t) := by
  refine ⟨hg.first,hg.second.plus hh.second,?_⟩
  simp only [mul_add]
  exact hg.prod.plus hh.prod

theorem Joint.scale (hg : Joint p f g) (b : ℝ) :
    Joint p f (fun t => g t*b) := by
  refine ⟨hg.first,hg.second.scale _,?_⟩
  simp only [← mul_assoc]
  exact hg.prod.scale _

theorem Tilt.parts (hp : Tilt p f) (hg : Joint p f g)
    (hh : FiniteMean p h) (hd : ∀ t, HasDerivAt g (h t) t) :
    Expect p h = Expect p (fun t => f t * g t) := by
  have hi : Integrable ((fun t => -(p t * f t)) * g) := by
    have hi := hg.prod
    simp only [FiniteMean,← mul_assoc] at hi
    simpa only [Pi.mul_def,neg_mul,Pi.neg_def] using hi.neg
  have ht := integral_mul_deriv_eq_deriv_mul_of_integrable (u:=p) (v:=g) (v':=h)
    (u':=fun t => -(p t*f t)) (fun x _ => hp.derivative x)
    (fun x _ => hd x) hh hi hg.second
  simpa only [Expect,neg_mul,integral_neg,neg_neg,mul_assoc] using ht

theorem Tilt.center (hp : Tilt p f) : Expect p f = 0 := by
  have h : Joint p f (fun _ => 1) :=
    ⟨hp.moment.first,hp.toLaw.constant 1,by simp only [mul_one]; exact hp.moment.first⟩
  have ht := hp.parts h (hp.toLaw.constant 0) (fun t => hasDerivAt_const t (1:ℝ))
  simpa only [mul_one,hp.toLaw.expect_const] using ht.symm

theorem Tilt.cov (hp : Tilt p f) (hg : Joint p f g)
    (hh : FiniteMean p h) (hd : ∀ t, HasDerivAt g (h t) t) :
    scatter p f g = Expect p h := by
  rw [scatter,hp.center,zero_mul,sub_zero,hp.parts hg hh hd]

theorem Tilt.bound (hp : Tilt p f) (hg : Joint p f g) (hk : Joint p h k)
    {g' : ℝ → ℝ} (hg' : FiniteMean p g') (hd : ∀ t, HasDerivAt g (g' t) t)
    (he : ∀ s t, duo h k s t ≤ duo f (fun r => g r + r*b) s t) :
    0 ≤ b+(Expect p g' - scatter p h k) := by
  have hu := hg.plus (hp.moment.scale b)
  have hv := hp.toLaw.compare hk hu he
  have hw : ∀ t, HasDerivAt (fun r => g r + r*b) (g' t+b) t := by
    intro t
    simpa only [one_mul] using (hd t).fun_add ((hasDerivAt_id' t).mul_const b)
  rw [hp.cov hu (hg'.plus (hp.toLaw.constant b)) hw,expect_plus hg' (hp.toLaw.constant b),
    hp.toLaw.expect_const] at hv
  linarith

end Exciton.Glaze
