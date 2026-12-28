module

public import Exciton.Matching
public import Exciton.Center

/-! Exact separation of the free gapped part. All terms not explicitly identified as strong remain in the interaction. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Matching

theorem equal_hop (a : Matching X) (x : X) (b : Bool) :
    hopping a.pairs (a.opposite x) b = hopping a.pairs x b := by
  change hopping a.pairs (a.pairs.mate x) b = _
  unfold hopping
  rw [a.pairs.inv]
  by_cases h : a.pairs.mate x = x
  · simp [h]
  rw [ite_eq_right (Ne.symm h),ite_eq_right h,add_comm]

theorem sum_hopping (a : Matching X) (b : Bool) :
    ∑ x, hopping a.pairs x b =
      ∑ x ∈ a.start, (2:ℂ) • hopping a.pairs x b := by
  let f x := if x ∈ a.start then hopping a.pairs x b else 0
  have h (x : X) : hopping a.pairs x b = f x + f (a.next.symm x) := by
    by_cases hx : x ∈ a.start
    · have ht : a.next.symm x ∉ a.start := fun h => a.separate _ h (by simpa using hx)
      simp [f,hx,ht]
    by_cases ht : a.next.symm x ∈ a.start
    · have he := a.equal_hop (a.next.symm x) b
      rw [(first ht).1,a.next.apply_symm_apply] at he
      simp [f,hx,ht,he]
    have he : a.pairs.mate x = x := by simp [pairs,opposite,hx,ht]
    simp [hopping,f,hx,ht,he]
  rw [sum_congr rfl (fun x _ => h x),sum_add_distrib,a.next.symm.sum_comp f,← sum_add_distrib,
    ← sum_subset (subset_univ a.start) (f := fun x => f x + f x)
      (by intro x _ hx; simp [f,hx])]
  exact sum_congr rfl fun x hx => by rw [two_smul]; simp [f,hx]

end Matching

variable {E : Type} [Fintype E] [DecidableEq E] {g : Net X E} {A B : E → ℝ}
    {a : Matching X} {e : X → E}

def FixedBonds (g : Net X E) (a : Matching X) (e : X → E) (A B : E → ℝ) :=
  Function.Injective e ∧ ∀ x ∈ a.start, g.src (e x) = x ∧ g.dst (e x) = a.next x ∧
    g.amp (e x) = 2 ∧ A (e x) = 0 ∧ B (e x) = 0

def weakSet (a : Matching X) (e : X → E) := univ \ a.start.image e

def perturb (g : Net X E) (a : Matching X) (e : X → E) (U : ℝ) (A B : E → ℝ) :=
  (∑ i ∈ weakSet a e, link a.pairs g A B i) - U • (∑ x, interaction a.pairs x)

omit [Fintype E] [DecidableEq E] in
theorem fixed_link (ha : FixedBonds g a e A B) (x : X) (hx : x ∈ a.start) :
    link a.pairs g A B (e x) =
    (2:ℂ) • hopping a.pairs x false + (2:ℂ) • hopping a.pairs x true := by
  obtain ⟨hs,hd,hw,h₁,h₂⟩ := ha.2 x hx
  have hm : a.pairs.mate x = a.next x := (Matching.first hx).1
  have hn := (Matching.first hx).2.2
  simp only [link,line,hopping,hd,hs,hm,ite_eq_right hn,h₁,h₂,hw,neg_zero,weight,
    Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,Complex.ofReal_ofNat,smul_add]
  abel

theorem centered_split (ha : FixedBonds g a e A B) (U : ℝ) :
    centered a.pairs g U A B = freeGen a.pairs + perturb g a e U A B := by
  have h := atomic_sum a.pairs
  rw [atomic,atomic] at h
  have h' : ∑ i ∈ a.start.image e, link a.pairs g A B i =
      ∑ x, hopping a.pairs x false + ∑ x, hopping a.pairs x true := by
    rw [sum_image ha.1.injOn,a.sum_hopping,a.sum_hopping,← sum_add_distrib]
    exact sum_congr rfl (fixed_link ha)
  rw [centered,molecular,perturb,weakSet,sum_sdiff_eq_sub (subset_univ _),h',
    ← sub_eq_of_eq_add' h,smul_add]
  abel

end Orbital
end Exciton
