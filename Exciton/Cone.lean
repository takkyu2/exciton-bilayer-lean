module

public import Exciton.Jordan

/-! A ground coefficient matrix splits into ground spectral parts whenever it is self-adjoint. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
variable {H : Mat (I × I)} {X : Type} [Fintype X] {P : X → Mat I} {U e : ℝ}

def Ground (H : Mat (I × I)) (e : ℝ) (C : Mat I) := H *ᵥ flat C = e • flat C

omit [DecidableEq I] in
theorem Ground.sub (h : Ground H e A) (k : Ground H e B) : Ground H e (A-B) := by
  rw [Ground,flat_sub,mulVec_sub,h,k,smul_sub]

omit [DecidableEq I] in
theorem Ground.smul (h : Ground H e A) (c : ℂ) : Ground H e (c • A) := by
  rw [Ground,show flat (c • A) = c • flat A from rfl,mulVec_smul,h,smul_comm]

def act (K : Mat I) (P : X → Mat I) (U : ℝ) (C : Mat I) :=
  K*C + C*Kᴴ + U • ∑ x, P x * C * (P x)ᴴ

theorem reshape (hh : -H = generator K K P U) (C : Mat I) :
    H *ᵥ flat C = -flat (act K P U C) := by
  rw [← neg_inj,neg_neg,← neg_mulVec,hh,generator,act]
  simp only [add_mulVec,sum_mulVec,smul_mulVec,flat_cross,flat_add,flat_smul,flat_sum,
    conjTranspose_one,one_mul,mul_one]

theorem ground_iff (hh : -H = generator K K P U) :
    Ground H e A ↔ act K P U A = (-e) • A := by
  have hx := @flat_inj I
  rw [Ground,reshape hh,neg_eq_iff_eq_neg]
  conv_rhs => rw [← hx.eq_iff,neg_smul,flat_neg,flat_smul]

theorem Ground.adjoint (h : Ground H e A) (hh : -H = generator K K P U) :
    Ground H e Aᴴ := by
  rw [ground_iff hh] at h ⊢
  have ht := congrArg Matrix.conjTranspose h
  simpa only [act,conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_sum,conjTranspose_smul,star_trivial,Matrix.mul_assoc,
    add_comm (Aᴴ * Kᴴ)] using ht

theorem orthogonal_trace (hu : 0 ≤ U) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hab : A*B = 0) (K : Mat I) (P : X → Mat I) :
    0 ≤ (A * act K P U B).trace := by
  have hba : B*A = 0 := by
    simpa only [conjTranspose_mul,hb.isHermitian.eq,ha.isHermitian.eq,conjTranspose_zero]
      using congrArg Matrix.conjTranspose hab
  rw [act,Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc A B,hab,zero_mul,add_zero,
    trace_add,trace_mul_cycle',← Matrix.mul_assoc,hba,zero_mul,trace_zero,zero_add,
    Matrix.mul_smul,trace_smul,Complex.real_smul,Matrix.mul_sum,trace_sum]
  exact mul_nonneg (by simp [Complex.nonneg_iff,hu])
    (sum_nonneg fun x _ => positive_trace ha (hb.mul_mul_conjTranspose_same (P x)))

theorem first_ground [Nonempty I] (h : H.IsHermitian) (hh : -H = generator K K P U)
    (hu : 0 ≤ U) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hab : A*B = 0) (he : Ground H (bottom h) (A-B)) : Ground H (bottom h) A := by
  have hz : (H - bottom h • (1:Mat (I × I))) *ᵥ flat A =
      (H - bottom h • (1:Mat (I × I))) *ᵥ flat B := by
    rw [← sub_eq_zero,← mulVec_sub,← flat_sub,sub_mulVec,smul_mulVec,one_mulVec,he,sub_self]
  apply lowest_null h
  rw [hz,sub_mulVec,smul_mulVec,one_mulVec,reshape hh,← flat_neg,← flat_smul,← flat_sub,
    flat_product,ha.isHermitian.eq,Matrix.mul_sub,Matrix.mul_neg,Matrix.mul_smul,hab,smul_zero,
    sub_zero,trace_neg,neg_nonpos]
  exact orthogonal_trace hu ha hb hab K P

theorem signed_ground [Nonempty I] (h : H.IsHermitian) (hh : -H = generator K K P U)
    (hu : 0 ≤ U) (hc : C.IsHermitian) (he : Ground H (bottom h) C) :
    ∃ A B : Mat I, A.PosSemidef ∧ B.PosSemidef ∧ A*B = 0 ∧ C = A-B ∧
      Ground H (bottom h) A ∧ Ground H (bottom h) B := by
  obtain ⟨A,B,ha,hb,hab,rfl⟩ := split_sign hc
  have hf := first_ground h hh hu ha hb hab he
  exact ⟨A,B,ha,hb,hab,rfl,hf,by simpa only [sub_sub_cancel] using hf.sub he⟩

end Magnet

end Exciton
