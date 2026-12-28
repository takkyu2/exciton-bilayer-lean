module

public import Exciton.Mild

/-! A compensated thermal two-point function is convex. Its initial derivative can be moved from one insertion to the other. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B P : Op I} {β t r α M : ℝ} {u v : I}
open scoped ComplexConjugate ComplexOrder

omit [Fintype I] [DecidableEq I] in
theorem herm_real (h : K.IsHermitian) (r : ℝ) : (r • K).IsHermitian :=
  h.smul (by simp [IsSelfAdjoint])

theorem heat_square (K : Op I) (t : ℝ) :
    exp ((t/2) • K) * exp ((t/2) • K) = exp (t • K) := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,add_halves]

theorem square_nonneg (A : Op I) : 0 ≤ (A * Aᴴ).trace.re := by
  simpa using Board.schwarz A 0

theorem sandwich_nonneg (h : K.IsHermitian) (A : Op I) (s t : ℝ) :
    0 ≤ (exp (s • K) * Aᴴ * exp (t • K) * A).trace.re := by
  let P := exp ((s/2) • K)
  let R := exp ((t/2) • K)
  have hp : Pᴴ = P := (herm_real h _).exp.eq
  have hr : Rᴴ = R := (herm_real h _).exp.eq
  have hn := square_nonneg (P * Aᴴ * R)
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hr,hp] at hn
  rw [← heat_square K s,← heat_square K t]
  change 0 ≤ (P * P * Aᴴ * (R * R) * A).trace.re
  simp only [← Matrix.mul_assoc] at hn ⊢
  rw [trace_mul_cycle] at hn
  simpa only [← Matrix.mul_assoc] using hn

def tiltedPair (K : Op I) (β α : ℝ) (A B : Op I) (t : ℝ) :=
  (transport K Aᴴ β (-↑α) t * B).trace.re

theorem tilted_nonneg (h : K.IsHermitian) (A : Op I) (β α t : ℝ) :
    0 ≤ tiltedPair K β α A A t := by
  rw [tiltedPair,transport,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_neg,neg_neg,
    ← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.re_ofReal_mul]
  exact mul_nonneg (Real.exp_pos _).le (sandwich_nonneg h A _ _)

omit [DecidableEq I] in
theorem turn_defect (h : K.IsHermitian) (α : ℝ) (A : Op I) :
    (defect K A ↑α)ᴴ = -(defect K Aᴴ (-↑α)) := by
  simp [defect,h.eq]
  abel

theorem tilted_left (h : K.IsHermitian) (A B : Op I) (β α t : ℝ) :
    HasDerivAt (tiltedPair K β α A B) (tiltedPair K β α (defect K A ↑α) B t) t := by
  let L := Complex.reCLM.comp (traceLinearMap (Finset I) ℝ ℂ).toContinuousLinearMap
  have hd := L.hasFDerivAt.comp_hasDerivAt t
    ((transport_deriv K Aᴴ β (-↑α) t).mul_const B)
  unfold tiltedPair
  rw [turn_defect h]
  simpa only [transport,Matrix.mul_neg,Matrix.neg_mul,smul_neg] using! hd

theorem trace_defect (K A B : Op I) (β α t : ℝ) :
    (transport K (defect K A (-↑α)) β (-↑α) t * B).trace =
      -(transport K A β (-↑α) t * defect K B ↑α).trace := by
  let F := exp ((β-t) • K)
  let G := exp (t • K)
  have hf : F * K = K * F := ((Commute.refl K).smul_left _).exp_left.eq
  have hg : K * G = G * K := ((Commute.refl K).smul_right _).exp_right.eq
  unfold transport
  rw [Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul,← smul_neg]
  congr 1
  change (F * (K * A - A * K + (-↑α:ℂ) • A) * G * B).trace =
    -(F * A * G * (K * B - B * K + (↑α:ℂ) • B)).trace
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,neg_smul,Matrix.mul_neg,Matrix.neg_mul,trace_add,trace_sub,trace_neg,trace_smul]
  rw [← Matrix.mul_assoc F K,hf,← Matrix.mul_assoc F A K,Matrix.mul_assoc (F*A) K G,hg]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_cycle _ _ K]
  simp only [← Matrix.mul_assoc]
  abel

theorem tilted_right (A B K : Op I) (β α t : ℝ) :
    HasDerivAt (tiltedPair K β α A B) (tiltedPair K β α A (defect K B ↑α) t) t := by
  let L := Complex.reCLM.comp (traceLinearMap (Finset I) ℝ ℂ).toContinuousLinearMap
  have hd := L.hasFDerivAt.comp_hasDerivAt t
    ((transport_deriv K Aᴴ β (-↑α) t).mul_const B)
  change HasDerivAt (tiltedPair K β α A B)
    (-(transport K (defect K Aᴴ (-↑α)) β (-↑α) t) * B).trace.re t at hd
  rwa [Matrix.neg_mul,trace_neg,trace_defect,neg_neg] at hd

theorem tilted_grows (h : K.IsHermitian) (A : Op I) (β α : ℝ)
    (hp : 0 ≤ tiltedPair K β α A (defect K A ↑α) 0) (ht : 0 ≤ t) :
    tiltedPair K β α A A 0 ≤ tiltedPair K β α A A t := by
  let D := defect K A ↑α
  have hmono : Monotone (tiltedPair K β α A D) := by
    apply monotone_of_deriv_nonneg (fun x => (tilted_left h A D β α x).differentiableAt)
    intro x
    rw [(tilted_left h A D β α x).deriv]
    exact tilted_nonneg h D _ _ _
  refine monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) (fun x _ =>
    (tilted_right A A K β α x).continuousAt.continuousWithinAt)
    (fun x _ => (tilted_right A A K β α x).differentiableAt.differentiableWithinAt)
    ?_ (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  intro x hx
  rw [(tilted_right A A K β α x).deriv]
  exact hp.trans (hmono (interior_subset hx))

end Exciton.Cold
