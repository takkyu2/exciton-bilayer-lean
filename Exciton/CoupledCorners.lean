module

public import Exciton.CoupledTimes

/-! Extension of boundary estimates from a single real heat segment to an arbitrary simplex of times. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

variable {ι : Type} [Fintype ι] {τ σ y : ι → ℝ} {F : (ι → ℂ) → ℂ} {b t : ℝ}

variable [DecidableEq ι]

def corner (i : ι) := fun j => if j=i then (1:ℝ) else 0
def remaining (τ : ι → ℝ) (i : ι) := fun j => if j=i then 0 else τ j/(1-τ i)

theorem corner_times (i : ι) : Times (corner i) := by
  exact ⟨fun j => by unfold corner; split <;> norm_num,by simp [corner]⟩

omit [DecidableEq ι] in
theorem Times.upper (h : Times τ) (i : ι) : τ i ≤ 1 :=
  (single_le_sum (f:=τ) (fun j _ => h.pos j) (mem_univ i)).trans_eq h.total

theorem Times.extreme (h : Times τ) (i : ι) (hi : τ i = 1) : τ = corner i := by
  ext j
  by_cases he : j = i
  · simp [he,hi,corner]
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset ι))
    (fun k _ _ => h.pos k)
  rw [sum_pair (Ne.symm he),h.total,hi] at hh
  rw [corner,ite_eq_right he]
  exact le_antisymm (by linarith) (h.pos _)

theorem Times.rest (h : Times τ) (i : ι) (hi : τ i < 1) : Times (remaining τ i) := by
  have hp := sub_pos.mpr hi
  constructor
  · intro j
    unfold remaining
    split
    · exact le_rfl
    exact div_nonneg (h.pos j) hp.le
  have he : remaining τ i = fun j => (τ j - τ i * corner i j) / (1-τ i) := by
    funext j
    by_cases hj : j = i <;> simp [remaining,hj,corner]
  rw [he,← Finset.sum_div,sum_sub_distrib,← Finset.mul_sum,h.total,(corner_times i).total,
    mul_one,div_self hp.ne']

theorem Times.build (_h : Times τ) (i : ι) (hi : τ i < 1) :
    mix (remaining τ i) (corner i) (τ i) = τ := by
  funext j
  by_cases he : j = i
  · simp [he,mix,corner,remaining]
  simp only [mix,corner,remaining,ite_eq_right he]
  have hp := sub_pos.mpr hi
  field_simp
  ring

omit [DecidableEq ι] in
theorem AtTimes.weaken (h : AtTimes F τ b) (ht : b ≤ t) : AtTimes F τ t := by
  intro y hy
  exact (h y hy).trans (mul_le_mul_of_nonneg_right ht (by linarith [height_nonneg y]))

theorem simplex_aux (hf : Regular F) (hb : 0 ≤ b) (hc : ∀ i, AtTimes F (corner i) b)
    (h : Times τ) (S : Finset ι) (hs : ∀ i, i ∉ S → τ i = 0) :
    AtTimes F τ (6^S.card*b) := by
  induction S using Finset.induction_on generalizing τ with
  | empty =>
    have he : τ = 0 := funext fun i => hs i (notMem_empty _)
    have hx := h.total
    simp [he] at hx
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    have hp : b ≤ 6^S.card * b := le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num))
    rcases (h.upper i).eq_or_lt with he|he
    · rw [h.extreme i he]
      exact (hc i).weaken (by linarith)
    have hr := h.rest i he
    have ht : ∀ j, j ∉ S → remaining τ i j = 0 := by
      intro j hj
      by_cases hx : j=i
      · simp [remaining,hx]
      simp [remaining,hx,hs j (by simp [hx,hj])]
    have hh := interpolate hf hr (corner_times i) (hb.trans hp)
      (ih hr ht) ((hc i).weaken hp) (h.pos i) he.le
    rwa [h.build i he] at hh

theorem simplex (hf : Regular F) (hb : 0 ≤ b) (hc : ∀ i, AtTimes F (corner i) b)
    (h : Times τ) : ‖F (fun i => (τ i:ℂ))‖ ≤ 6^(Fintype.card ι)*b := by
  have he := simplex_aux hf hb hc h univ (fun i hn => (hn (mem_univ i)).elim) 0 (by simp)
  have heq : assemble τ 0 = (fun i => (τ i:ℂ)) := by ext i; simp [assemble]
  simpa [heq,lengthOne] using he

end Coupled

end Exciton
