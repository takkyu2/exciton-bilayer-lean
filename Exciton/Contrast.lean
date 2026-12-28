module

public import Exciton.Region

/-! The difference of the particle and hole midpoint insertions has zero overlap across a disconnected cut. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B P : Op I} {β t r α M : ℝ} {u v : I}
variable {L R V : Op I} {S : I → Prop}

def contrast (P : Op I) (u : I) :=
  bit u true * P * bit u false - bit u false * P * bit u true

theorem contrast_adj (h : P.IsHermitian) (u : I) : (contrast P u)ᴴ = contrast P u := by
  simp [contrast,h.eq,Matrix.mul_assoc]

theorem contrast_right (h : ∀ p, Commute R (bit u p)) (L : Op I) :
    contrast (L*R) u = contrast L u * R := by
  simp only [contrast,Matrix.sub_mul,Matrix.mul_assoc,(h true).eq,(h false).eq]

theorem contrast_left (h : ∀ p, Commute L (bit u p)) (R : Op I) :
    contrast (L*R) u = L * contrast R u := by
  simp only [contrast,Matrix.mul_sub,← Matrix.mul_assoc,(h true).symm.eq,(h false).symm.eq]

theorem commute_contrast (h : Commute L R) (hu : ∀ p, Commute L (bit u p)) :
    Commute L (contrast R u) :=
  (((hu true).mul_right h).mul_right (hu false)).sub_right
    (((hu false).mul_right h).mul_right (hu true))

theorem bit_contrast (h : u ≠ v) (hr : ∀ p, Commute R (bit u p)) (p : Bool) :
    Commute (bit u p) (contrast R v) := by
  have he (a b : Bool) : Commute (bit u p) (bit v a * R * bit v b) := by
    have ha := eq_neg_of_add_eq_zero_left (bit_cross h p a)
    have hb := eq_neg_of_add_eq_zero_left (bit_cross h p b)
    rw [Commute,SemiconjBy]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ha,Matrix.neg_mul,Matrix.mul_assoc _ (bit u p),
      (hr p).symm.eq,← Matrix.mul_assoc,Matrix.neg_mul,Matrix.mul_assoc _ (bit u p),hb,
      Matrix.mul_neg,neg_neg,← Matrix.mul_assoc]
  exact (he true false).sub_right (he false true)

theorem contrast_zero (h : Commute L R) (hu : ∀ p, Commute R (bit u p))
    (hv : ∀ p, Commute L (bit v p)) (hn : u ≠ v) :
    (contrast (L*R) u * contrast (L*R) v).trace = 0 := by
  let V := R * contrast R v
  have hc : Commute V (bit u true * L) :=
    ((hu true).mul_left (bit_contrast hn hu true).symm).mul_right
      (h.mul_right (commute_contrast h hv)).symm
  have he : contrast (L*R) u * contrast (L*R) v = contrast L u * L * V := by
    rw [contrast_right hu,contrast_left hv,← Matrix.mul_assoc,Matrix.mul_assoc _ R L,
      h.symm.eq]
    simp only [V,Matrix.mul_assoc]
  rw [he,contrast,Matrix.sub_mul,Matrix.sub_mul,trace_sub,sub_eq_zero]
  let X := bit u true * L
  let Y := bit u false * L
  change (X * bit u false * L * V).trace = (Y * bit u true * L * V).trace
  rw [Matrix.mul_assoc X,Matrix.mul_assoc X,trace_mul_comm,Matrix.mul_assoc _ V,hc.eq]
  simp only [Y,Matrix.mul_assoc]

theorem Apart.contrast_zero (h : Apart S K) (hu : S u) (hv : ¬ S v) (t : ℝ) :
    (contrast (exp (t • K)) u * contrast (exp (t • K)) v).trace = 0 := by
  obtain ⟨L,R,rfl,hL,hR⟩ := h
  have hc := ((hL.cross hR).smul_left t).smul_right t
  rw [smul_add,Matrix.exp_add_of_commute _ _ hc]
  refine Cold.contrast_zero hc.exp_left.exp_right ?_ ?_ (by rintro rfl; contradiction)
  · intro p
    exact (((commute_iff_zero ..).mpr (hR.outside u (not_not.mpr hu) p)).symm.smul_left t).exp_left
  intro p
  exact (((commute_iff_zero ..).mpr (hL.outside v hv p)).symm.smul_left t).exp_left

end Exciton.Cold
