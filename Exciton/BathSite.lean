module

public import Mathlib

/-! Conditional resampling on a finite product, with strictly positive masses. -/

@[expose] public section
noncomputable section
open Finset Function
namespace Exciton.Bath
set_option backward.isDefEq.respectTransparency false

variable {I T : Type} [DecidableEq I] [Fintype T] [Nonempty T]
    {p f g : (I → T) → ℝ} {i j : I} {x y : I → T} {a b : T} {d : ℝ}


def mass (p : (I → T) → ℝ) (i : I) (x : I → T) := ∑ a, p (update x i a)

def prob (p : (I → T) → ℝ) (i : I) (x : I → T) (a : T) := p (update x i a) / mass p i x

def resample (p : (I → T) → ℝ) (i : I) (f : (I → T) → ℝ) (x : I → T) :=
  ∑ a, prob p i x a * f (update x i a)

theorem mass_pos (hp : ∀ x, 0 < p x) (i : I) (x : I → T) : 0 < mass p i x :=
  sum_pos (fun _ _ => hp _) univ_nonempty

theorem prob_pos (hp : ∀ x, 0 < p x) (i : I) (x : I → T) (a : T) : 0 < prob p i x a :=
  div_pos (hp _) (mass_pos hp ..)

theorem prob_sum (hp : ∀ x, 0 < p x) (i : I) (x : I → T) : ∑ a, prob p i x a = 1 := by
  simp only [prob,← sum_div]
  exact div_self (mass_pos hp i x).ne'

omit [Nonempty T] in
theorem resample_fixed (p f : (I → T) → ℝ) (i : I) (x : I → T) (a : T) :
    resample p i f (update x i a) = resample p i f x := by
  simp only [resample,prob,mass,update_idem]

omit [Nonempty T] [Fintype T] in
def swapAt (i : I) : Equiv.Perm ((I → T) × T) :=
  Involutive.toPerm (fun z => (update z.1 i z.2,z.1 i)) (by
    rintro ⟨x,a⟩
    simp only [update_self,update_idem,update_eq_self])

omit [Nonempty T] in
theorem balance (p : (I → T) → ℝ) (i : I) (x : I → T) (a : T) :
    p (update x i a) * prob p i (update x i a) (x i) = p x * prob p i x a := by
  simp only [prob,mass,update_idem,update_eq_self]
  ring

variable [Fintype I]

def avg (p f : (I → T) → ℝ) := ∑ x, p x * f x

def covar (p f g : (I → T) → ℝ) := avg p (fun x => f x * g x) - avg p f * avg p g

structure Law (p : (I → T) → ℝ) : Prop where
  pos : ∀ x, 0 < p x
  norm : ∑ x, p x = 1

theorem stationary (h : Law p) (i : I) (f : (I → T) → ℝ) :
    avg p (resample p i f) = avg p f := by
  let F := fun z : (I → T) × T => p z.1 * prob p i z.1 z.2 * f z.1
  have he := Equiv.sum_comp (swapAt (T:=T) i) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  have hu (x : I → T) (a : T) : F (swapAt i (x,a)) = p x * prob p i x a * f (update x i a) := by
    change p (update x i a) * prob p i (update x i a) (x i) * _ = _
    rw [balance]
    rfl
  simp only [hu] at he
  simp only [F,← sum_mul,← mul_sum,prob_sum h.pos,mul_one] at he
  unfold avg resample
  simp only [mul_sum]
  simpa only [mul_sum,mul_assoc] using he

end Exciton.Bath
