module

public import Exciton.Circle

/-! An entropy bound against a finite trial subset. No invariance of the angle law is needed. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

section
variable {I J : Type}

theorem change_sites [Fintype I] (f : (I → J) → ℝ)
    (hd : ∀ θ φ : I → J, ∀ i : I, (∀ o, o ≠ i → θ o = φ o) → |f φ - f θ| ≤ ε)
    (θ φ : I → J) :
    f φ - f θ ≤ Fintype.card I * ε := by
  classical
  have hh (S : Finset I) : f (fun i => if i ∈ S then φ i else θ i) - f θ ≤ S.card * ε := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have hh := (abs_le.mp (hd (fun j => if j ∈ S then φ j else θ j)
        (fun j => if j ∈ insert i S then φ j else θ j) i (by
          intro o ho; simp [ho]))).2
      rw [card_insert_of_notMem hi,Nat.cast_succ]
      linarith
  simpa using hh univ

variable [Fintype I] [Fintype J] [Nonempty J]

theorem finite_trial (w e : I → ℝ) (a : J → I) (hi : Function.Injective a)
    (hw : ∀ i, 0 < w i) (C D : ℝ)
    (ht : ∀ i j, Real.log (w i) + e i - Real.log (w (a j)) ≤ C)
    (hd : Fintype.card I * Real.exp (-D) = Fintype.card J) :
    (∑ i, w i * e i) / (∑ i, w i) ≤ C+D := by
  classical
  let g (i : I) := w i * (e i - (C+D) + 1)
  have hp (i j) : g i ≤ Real.exp (-D) * w (a j) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (e i - (C+D))) (hw i).le).trans
    rw [← Real.exp_log (hw i),← Real.exp_log (hw (a j)),← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [ht i j])
  have hh (j : J) : ∑ i, g i ≤ Fintype.card J * w (a j) := by
    apply (sum_le_sum fun i (_ : i ∈ univ) => hp i j).trans
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,hd]
  have hm : ∑ j, w (a j) ≤ ∑ i, w i := by
    rw [← sum_image hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hw i).le)
  have hz := sum_le_sum fun j (_ : j ∈ univ) => hh j
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hz
  have hk := (le_of_mul_le_mul_left hz (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card J : ℝ))).trans hm
  have : Nonempty I := Nonempty.map a inferInstance
  rw [div_le_iff₀ (sum_pos (fun i _ => hw i) univ_nonempty)]
  simp only [g,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul] at hk
  linarith
end

end Torus

end Exciton
