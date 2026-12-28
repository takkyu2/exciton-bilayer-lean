module

public import Exciton.Bounds

/-! Two imaginary times and two different Hamiltonians. Only row and column sum bounds are required for the intervening operators. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate Kronecker
variable {I : Type} [Fintype I] {A B X Y : Mat I} {a b r t : ℝ}

theorem Bound.sub (ha : Bound X a) (hb : Bound Y b) : Bound (X-Y) (a+b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem Bound.bar (ha : Bound X a) : Bound (bar X) a := by
  simpa [Bound] using ha

theorem Bound.mul (ha : Bound X a) (hb : Bound Y b) : Bound (X*Y) (a*b) := by
  have hrow (X Y : Mat I) (a b : ℝ) (h : Bound X a) (k : Bound Y b) (i : I) :
      (∑ j, ‖(X*Y) i j‖) ≤ a*b := by
    have hb' : 0 ≤ b := (sum_nonneg fun _ _ => norm_nonneg _).trans (k.1 i)
    simp only [Matrix.mul_apply]
    refine (sum_le_sum fun j _ => norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.1 i) hb')
    rw [sum_mul]
    exact sum_le_sum fun j _ => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (k.1 j) (norm_nonneg _)
  refine ⟨hrow X Y a b ha hb,fun j => ?_⟩
  simpa only [← conjTranspose_mul,conjTranspose_apply,norm_star,mul_comm b a] using
    hrow _ _ _ _ hb.adj ha.adj j

theorem Bound.cross (ha : Bound X a) (hb : Bound Y b) (h : 0 ≤ a) :
    Bound (cross X Y) (a*b) := ha.kron hb.bar h

namespace Spread

variable [DecidableEq I]

def two (A B X Y : Mat I) (s : ℝ) := (bridge A X B s * Y).trace.re

theorem two_left (A B X Y : Mat I) (s : ℝ) :
    HasDerivAt (two A B X Y) (two A B (A*X-X*B) Y s) s :=
  (Complex.reCLM.comp (traceLinearMap I ℝ ℂ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt s
    ((bridge_deriv A X B s).mul_const Y)

theorem two_right (A B X Y : Mat I) (s : ℝ) :
    HasDerivAt (two A B X Y) (two A B X (Y*A-B*Y) s) s := by
  have h₁ := ((Commute.refl A).smul_left s).exp_left.eq
  have h₂ := ((Commute.refl B).smul_right (1-s)).exp_right.eq
  apply (two_left A B X Y s).congr_deriv
  unfold two bridge
  simp only [Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re]
  rw [← Matrix.mul_assoc _ A,h₁,← Matrix.mul_assoc _ X B,Matrix.mul_assoc _ B,h₂]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm A]
  simp only [Matrix.mul_assoc]

theorem two_pos (ha : A.IsHermitian) (hb : B.IsHermitian) (X : Mat I) (s : ℝ) :
    0 ≤ two A B X Xᴴ s := by
  let L := exp ((1/2:ℝ) • s • A)
  let R := exp ((1/2:ℝ) • (1-s) • B)
  have hl : Lᴴ = L := ((ha.smul (by simp [IsSelfAdjoint])).smul (by simp [IsSelfAdjoint])).exp.eq
  have hr : Rᴴ = R := ((hb.smul (by simp [IsSelfAdjoint])).smul (by simp [IsSelfAdjoint])).exp.eq
  have hn : 0 ≤ ((L*X*R) * (L*X*R)ᴴ).trace.re := by simpa using Board.schwarz (L*X*R) 0
  rw [conjTranspose_mul,conjTranspose_mul,hr,hl] at hn
  rw [two,bridge,← exp_half (s • A),← exp_half ((1-s) • B)]
  change 0 ≤ (L * L * X * (R * R) * Xᴴ).trace.re
  simp only [← Matrix.mul_assoc] at hn ⊢
  rw [trace_mul_cycle] at hn
  simpa only [← Matrix.mul_assoc] using hn

theorem two_inc (ha : A.IsHermitian) (hb : B.IsHermitian) (X : Mat I) :
    Monotone (two A B (A*X-X*B) Xᴴ) := by
  apply monotone_of_deriv_nonneg (fun x => (two_right ..).differentiableAt)
  intro x
  rw [(two_right ..).deriv]
  have h := two_pos ha hb (A*X-X*B) x
  rwa [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,ha.eq,hb.eq] at h

theorem two_between (ha : A.IsHermitian) (hb : B.IsHermitian) (X : Mat I)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    two A B X Xᴴ t ≤ max (two A B X Xᴴ 0) (two A B X Xᴴ 1) := by
  let F := two A B X Xᴴ
  let D := two A B (A*X-X*B) Xᴴ
  have hd (x) : HasDerivAt F (D x) x := two_left ..
  rcases le_total (D t) 0 with h|h
  · apply le_max_of_le_left
    apply antitoneOn_of_deriv_nonpos (convex_Iic t) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) _ ht.1 (le_refl t) ht.1
    intro x hx
    rw [(hd _).deriv]
    exact (two_inc ha hb X (interior_subset hx)).trans h
  apply le_max_of_le_right
  apply monotoneOn_of_deriv_nonneg (convex_Ici t) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) _ (le_refl t) ht.2 ht.2
  intro x hx
  rw [(hd _).deriv]
  exact h.trans (two_inc ha hb X (interior_subset hx))

theorem two_bound (ha : A.IsHermitian) (hb : B.IsHermitian) (hx : Bound X a)
    (hA : (exp A).trace.re ≤ r) (hB : (exp B).trace.re ≤ r)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : two A B X Xᴴ t ≤ a*a*r := by
  apply (two_between ha hb X ht).trans
  simp only [two,bridge,zero_smul,one_smul,sub_zero,sub_self,exp_zero,one_mul,mul_one]
  rw [trace_mul_cycle _ (exp B),trace_mul_cycle Xᴴ X (exp B),Matrix.mul_assoc (exp A)]
  refine max_le ?_ ?_
  · rw [Matrix.mul_assoc]
    exact ((Complex.re_le_norm _).trans (symmetric_insertion (hx.adj.mul hx) hb)).trans
      (mul_le_mul_of_nonneg_left hB (mul_self_nonneg _))
  exact ((Complex.re_le_norm _).trans (symmetric_insertion (hx.mul hx.adj) ha)).trans
    (mul_le_mul_of_nonneg_left hA (mul_self_nonneg _))

theorem two_schwarz (ha : A.IsHermitian) (hb : B.IsHermitian) (X Y : Mat I) (s : ℝ) :
    2 * two A B X Y s ≤ two A B X Xᴴ s + two A B Yᴴ Y s := by
  let L := exp ((1/2:ℝ) • s • A)
  let R := exp ((1/2:ℝ) • (1-s) • B)
  have hl : Lᴴ = L := ((ha.smul (by simp [IsSelfAdjoint])).smul (by simp [IsSelfAdjoint])).exp.eq
  have hr : Rᴴ = R := ((hb.smul (by simp [IsSelfAdjoint])).smul (by simp [IsSelfAdjoint])).exp.eq
  have h := Board.schwarz (L*X*R) (R*Y*L)
  rw [conjTranspose_mul,conjTranspose_mul,hr,hl,conjTranspose_mul,conjTranspose_mul,hr,hl] at h
  have he (P Q : Mat I) : two A B P Q s = (L*P*R*R*Q*L).trace.re := by
    rw [two,bridge,← exp_half (s • A),← exp_half ((1-s) • B),trace_mul_cycle (L*P*R*R) Q L]
    simp only [L,R,Matrix.mul_assoc]
  simp only [he]
  simpa only [← Matrix.mul_assoc] using h

theorem two_control (ha : A.IsHermitian) (hb : B.IsHermitian) (hx : Bound X a)
    (hy : Bound Y b) (hA : (exp A).trace.re ≤ r) (hB : (exp B).trace.re ≤ r)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |two A B X Y t| ≤ (a*a+b*b)/2*r := by
  have h₁ := two_bound ha hb hx hA hB ht
  have h₂ := two_bound ha hb hy.adj hA hB ht
  have h₃ := two_bound ha hb hy.neg.adj hA hB ht
  have h₄ := two_schwarz ha hb X Y t
  have h₅ := two_schwarz ha hb X (-Y) t
  rw [conjTranspose_conjTranspose] at h₂ h₃
  have h₆ : two A B X (-Y) t = -two A B X Y t := by
    simp [two]
  rw [h₆] at h₅
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Spread

end Exciton
