module

public import Exciton.Bloch

/-! Identify the Bloch family with the one-body hopping of the spinless layers, and lift periodic wave functions to a larger box. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
open Weak

variable {X : Type} [DecidableEq X] [Fintype X]

def oneSite (x : X) : Fixed X 1 := ⟨{x},by simp⟩

omit [Fintype X] [DecidableEq X] in
theorem oneSite_bijective : Function.Bijective (oneSite (X := X)) := by
  constructor
  · intro x y h
    exact singleton_inj.mp (congrArg Subtype.val h)
  rintro ⟨s,hs⟩
  obtain ⟨x,rfl⟩ := card_eq_one.mp hs
  exact ⟨x,rfl⟩

theorem O_one (x y i j : X) :
    O 1 x y (oneSite i) (oneSite j) = if x = i ∧ y = j then (1:ℂ) else 0 := by
  by_cases h : x = i
  · subst i
    have he : ({x} : Finset X).filter (fun z => Fintype.equivFin X z < Fintype.equivFin X x) = ∅ := by
      ext z
      simp only [mem_filter,mem_singleton,notMem_empty,iff_false]
      rintro ⟨rfl,h⟩
      exact (lt_irrefl _ h)
    simp [O,oneSite,singleHop_apply,flipAt,jw,eq_comm,he]
  simp [O,oneSite,singleHop_apply,h]

variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

def phases (b : ι → ℝ) (i : ι) := Complex.exp ((b i) * Complex.I)

theorem walk_one (w : Edge P → ℝ) (b : ι → ℝ) :
    (walk (grid w) 1 (fun e => b e.2)).submatrix oneSite oneSite =
    ∑ i, phases b i • translation w i := by
  ext x y
  simp only [submatrix_apply,walk,Fintype.sum_prod_type,Matrix.sum_apply,Matrix.smul_apply,
    O_one,grid,smul_eq_mul,mul_ite,mul_one,mul_zero,translation,Matrix.of_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single y]
  · simp [weight,phases,eq_comm,mul_comm]
  · intro j _ hj
    simp [hj]
  simp

theorem kinetic_bloch (w : Edge P → ℝ) (b : ι → ℝ) :
    (kinetic (grid w) 1 (fun e => b e.2)).submatrix oneSite oneSite = bloch w (phases b) := by
  rw [kinetic,submatrix_add,Pi.add_apply,Pi.add_apply,← conjTranspose_submatrix,walk_one,conjTranspose_sum,
    bloch,sum_add_distrib]
  simp [conjTranspose_smul]

def back (x : Point P) (i : ι) := x - unit P i

omit [Fintype ι] [∀ i, NeZero (P i)] in
@[simp] theorem back_tip (x : Point P) (i : ι) : back (tip (x,i)) i = x := by simp [back,tip]
omit [Fintype ι] [∀ i, NeZero (P i)] in
@[simp] theorem tip_back (x : Point P) (i : ι) : tip (back x i,i) = x := by simp [back,tip]

omit [Fintype ι] in
theorem internal_back (x : Box P N) (i : ι) :
    within P N (back x i) = back (within P N x) i := by
  apply tip_inj i
  dsimp only
  rw [← internal_value,tip_back,tip_back]

theorem translation_act (w : Edge P → ℝ) (v : Point P → ℂ) (x : Point P) (i : ι) :
    (translation w i *ᵥ v) x = (w (back x i,i):ℂ) * v (back x i) := by
  rw [mulVec,dotProduct,sum_eq_single (back x i)]
  · simp [translation]
  · intro y _ hn
    have h : x ≠ tip (y,i) := by
      rintro rfl
      simp at hn
    simp [translation,h]
  simp

theorem translation_act_adj (w : Edge P → ℝ) (v : Point P → ℂ) (x : Point P) (i : ι) :
    ((translation w i)ᴴ *ᵥ v) x = (w (x,i):ℂ) * v (tip (x,i)) := by
  rw [mulVec,dotProduct,sum_eq_single (tip (x,i))]
  · simp [translation]
  · intro y _ hn
    simp [translation,hn]
  simp

theorem lift_bloch (w : Edge P → ℝ) (p : ι → ℂ) (v : Point P → ℂ) :
    bloch (repeatCell P N w) p *ᵥ (v ∘ within P N) = (bloch w p *ᵥ v) ∘ within P N := by
  funext x
  simp only [bloch,sum_mulVec,add_mulVec,smul_mulVec,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
    translation_act,translation_act_adj,Function.comp_apply,repeatCell,internal_back,internal_value]

end Torus
end Exciton
