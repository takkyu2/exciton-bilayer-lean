module

public import Exciton.Flexible

/-! Hermitian part of the contour deformation on hopping variables, in the original sector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Weak
set_option backward.isDefEq.respectTransparency false

open Expansion
open scoped ComplexConjugate Kronecker
variable {X E Y : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {g : Net X E} {Ω I T : Finset E} {m d n C Δ : ℕ} {U β b t x : ℝ} {A B : E → ℝ}
    {a : X → Y} {z : ℂ} {y : E → ℂ} {f f' : E → ℝ}

omit [Fintype E] [DecidableEq E] in
theorem zero_bond (g : Net X E) (m : ℕ) (β : ℝ) (A B : E → ℝ) (e : E) :
    (bond g m β A B 0 e).IsHermitian := by
  simp [IsHermitian,bond,phase,link,conjTranspose_kronecker,add_comm]

theorem scaled_matrix (g : Net X E) (m : ℕ) (U β : ℝ) (Ω : Finset E)
    (A B : E → ℝ) (f : E → ℝ) :
    matrix (reweight g Ω f) m U β A B 0 = matrix g m U β A B 0 +
      ∑ i ∈ Ω, ((f i:ℂ) - 1) • bond g m β A B 0 i := by
  have hs (i : E) : bond (reweight g Ω f) m β A B 0 i =
      bond g m β A B 0 i + (if i ∈ Ω then ((f i:ℂ)-1) • bond g m β A B 0 i else 0) := by
    by_cases hi : i ∈ Ω
    · simp [reweight,bond,phase,link,hi]
      module
    simp [reweight,bond,hi]
  simp only [matrix,hs,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,add_assoc]

private theorem scaled_symm {J : Type} {W : Mat J} (hw : W.IsHermitian) (u : ℂ) :
    symmPart ((u-1) • W) = ((u.re:ℂ)-1) • W := by
  rw [symmPart,conjTranspose_smul,hw.eq,← smul_add,← add_smul,star_sub,star_one,
    Complex.star_def,sub_add_sub_comm,Complex.add_conj]
  module

theorem real_active (hg : Proper g) (m : ℕ) (U β : ℝ) (Ω : Finset E)
    (A B : E → ℝ) (y : E → ℂ) :
    symmPart (active Ω (matrix g m U β A B 0) (bond g m β A B 0) y) =
      (-β) • H (reweight g Ω (fun i => (y i).re)) m U 0 0 := by
  rw [← matrix_zero (g:=reweight g Ω (fun i => (y i).re)) (show Proper _ from hg) m U β A B,
    scaled_matrix,active]
  have hk : (matrix g m U β A B 0).IsHermitian := by rw [matrix_zero hg]; exact H_scale ..
  have h : ∀ i, symmPart ((y i-1) • bond g m β A B 0 i) =
      (((y i).re:ℂ)-1) • bond g m β A B 0 i := fun i => scaled_symm (zero_bond ..) _
  simp only [symmPart,conjTranspose_add,conjTranspose_sum,smul_add,hk.eq,smul_sum] at h ⊢
  rw [add_add_add_comm,← sum_add_distrib,sum_congr rfl (fun i _ => h i)]
  module

end Exciton.Weak
