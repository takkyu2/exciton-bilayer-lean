module

public import Exciton.Complete
public import Exciton.Cooling

/-! Hilbert–Schmidt contraction of shifted heat and creation / annihilation matrices. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {J : Type} [Fintype J] [DecidableEq J]
    {X Y W : Mat J}

def mass (X : Mat J) := (X*Xᴴ).trace.re

def Shrinks (X : Mat J) := ∀ Y : Mat J, mass (X*Y) ≤ mass Y

omit [DecidableEq J] in
theorem mass_eq (X : Mat J) : mass X = ∑ i, ∑ j, ‖X i j‖^2 := by
  simp only [mass,trace,diag_apply,Matrix.mul_apply,Complex.re_sum,gram_entry]

omit [DecidableEq J] in
theorem Shrinks.mul (hx : Shrinks X) (hy : Shrinks Y) : Shrinks (X*Y) := by
  intro Z
  rw [Matrix.mul_assoc]
  exact (hx _).trans (hy _)

theorem shrinks_unit (h : Xᴴ * X = 1) : Shrinks X := by
  intro Y
  rw [mass,conjTranspose_mul,← Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul]
  exact le_rfl

theorem shrinks_diag (d : J → ℂ) (hd : ∀ i, ‖d i‖ ≤ 1) : Shrinks (diagonal d) := by
  intro Y
  rw [mass_eq,mass_eq]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [diagonal_mul,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hd _)) _

theorem bounded_heat {K : Mat J} [Nonempty J] (h : (-K).IsHermitian)
    {s : ℝ} (hs : 0 ≤ s) :
    Shrinks (exp (s • (K + bottom h • (1:Mat J)))) := by
  let V := h.eigenvectorUnitary.val
  let d (i) : ℂ := s * ((bottom h:ℂ) - (h.eigenvalues i:ℂ))
  have hl : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hr : V * Vᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  let D := diagonal (fun i => (h.eigenvalues i : ℂ))
  have he : -K = V * D * Vᴴ := h.spectral_theorem
  have hc : Through V (-K) D := by
    rw [Through,he,Matrix.mul_assoc,hl,mul_one]
  have hf : Through V (s • (K + bottom h • (1:Mat J))) (diagonal d) := by
    have ht := (((Through.one (V := V)).real (bottom h)).sub hc).real s
    rw [sub_neg_eq_add,add_comm] at ht
    convert ht using 1
    ext i j
    by_cases hij : i = j <;> simp [d,D,hij,Complex.real_smul]
  have hx := hf.exp
  have ht : exp (s • (K + bottom h • (1:Mat J))) = V * exp (diagonal d) * Vᴴ := by
    rw [← hx,Matrix.mul_assoc,hr,mul_one]
  rw [ht,exp_entries]
  refine ((shrinks_unit hl).mul (shrinks_diag _ ?_)).mul (shrinks_unit (by rwa [conjTranspose_conjTranspose]))
  intro i
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  simp only [d,Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re]
  exact mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr ((lowest h).2 i))

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A : Op I} {n : ℕ} {s : ℝ}

theorem shrinks_bit (x : I) (p : Bool) : Shrinks (bit x p) := by
  intro Y
  rw [mass,conjTranspose_mul,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,bit_adj]
  have he : bit x (!p) * bit x p = diagonal (fun t => if decide (x ∈ t) = !p then 1 else (0:ℂ)) := by
    simpa using bit_number x (!p)
  rw [he,Matrix.mul_assoc,trace,Complex.re_sum,mass_eq]
  apply sum_le_sum
  intro i _
  rw [diag_apply,diagonal_mul]
  split
  · simp only [one_mul,Matrix.mul_apply,Complex.re_sum,gram_entry,le_refl]
  rw [zero_mul,Complex.zero_re]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem shrink_words (h : (-K).IsHermitian)
    (hw : Word (K + bottom h • (1:Op I)) n s A) : Shrinks A := by
  induction hw with
  | delay _ hs => exact bounded_heat h hs
  | leaf x p _ => exact shrinks_bit x p
  | mul _ _ ih ik => exact ih.mul ik

theorem Shrinks.entry (h : Shrinks X) (i j : J) :
    ‖X i j‖ ≤ 1 + mass (1:Mat J) := by
  have hh := h 1
  rw [mul_one,mass_eq] at hh
  have h₁ : ‖X i j‖ ^ 2 ≤ mass (1:Mat J) :=
    le_trans (single_le_sum (f := fun k => ‖X i k‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ _))
      ((single_le_sum (f := fun i => ∑ k, ‖X i k‖^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)).trans hh)
  nlinarith [sq_nonneg (‖X i j‖-1)]

theorem make_deep (h : (-K).IsHermitian) (f : Op I →ₗ[ℂ] ℂ) :
    ∃ M, Deep (K + bottom h • (1:Op I)) f M := by
  let b := 1 + mass (1:Op I)
  have hb : 0 ≤ b := by
    unfold b; rw [mass_eq]; exact add_nonneg zero_le_one
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  let C := ∑ i, ∑ j, b * ‖f (dot i j)‖
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hc,fun n s A hw => ?_⟩
  have ht := shrink_words h hw
  have hh : A = ∑ i, ∑ j, A i j • dot i j := by
    ext; simp [Matrix.sum_apply,dot,Matrix.single_apply,ite_and]
  rw [hh,map_sum]
  refine le_trans ?_ (le_mul_of_one_le_right hc (one_le_pow₀ (by norm_num)))
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [map_sum]
  apply (norm_sum_le ..).trans
  exact sum_le_sum fun j _ => by
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_right (ht.entry i j) (norm_nonneg _)

end Exciton.Cold
