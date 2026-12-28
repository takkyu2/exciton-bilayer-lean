module

public import Exciton.PulseId

/-! Removing two auxiliary letters in a uniform angular comparison without rotating the observable through the heat kernel. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

variable {J K : Mat (Pair n)} {L : List (Letter × ℝ)}

def gapTrace (A B : Mat I) (y : ℂ) (L : Mat I) (x : ℝ) :=
  (A * L * B).trace - x*y

theorem combine (h : Zone n v g κ) (hv : 1 ≤ v) (A B : Mat (Pair n)) (y : ℂ)
    (h₁ : ‖gapTrace A B y (red n κ * blue n κ) 1‖ ≤ b)
    (h₂ : ‖gapTrace A B y (blue n κ * red n κ) 1‖ ≤ b)
    (h₃ : ‖gapTrace A B y (ivory n κ * ivory n κ) (κ*v/2*(κ*v/2))‖ ≤ b)
    (h₄ : ‖gapTrace A B y (ivory n κ) (κ*v/2)‖ ≤ b) :
    ‖(A * B).trace - y‖ ≤ 4*b := by
  let E := gapTrace A B y
  let u := redWeight v
  let w := driftWeight v κ
  let c := identityMass n κ
  have he : (c:ℂ) * ((A * B).trace - y) =
      (u:ℂ)*E (red n κ * blue n κ) 1 + ((1-u:ℝ):ℂ)*E (blue n κ * red n κ) 1 +
        E (ivory n κ * ivory n κ) (κ*v/2*(κ*v/2)) + (w:ℂ)*E (ivory n κ) (κ*v/2) := by
    have hh := congrArg (fun M => (A * M * B).trace) (resolve n κ v)
    simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,
      trace_add,trace_smul,smul_eq_mul] at hh
    have hp := congrArg Complex.ofReal (symbol_weight h)
    push_cast at hp
    dsimp only [c,u,w,E,gapTrace]
    push_cast
    push_cast at hh
    linear_combination -hh + y*hp
  obtain ⟨hs,ht,hw⟩ := weights_bound h hv
  have hb := (norm_nonneg _).trans h₁
  calc
    _ ≤ ‖(c:ℂ) * ((A * B).trace - y)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact le_mul_of_one_le_left (norm_nonneg _) ((mass_ge h hv).trans (le_abs_self _))
    _ ≤ _ := by
      rw [he]
      apply (norm_add_le ..).trans
      apply (add_le_add_left (norm_add_le ..) _).trans
      apply (add_le_add_left (add_le_add_left (norm_add_le ..) _) _).trans
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ u from hs),
        abs_of_nonneg (show 0 ≤ 1-u from sub_nonneg.mpr ht)]
      have ha : 0 ≤ 1-u := sub_nonneg.mpr ht
      have hn := mul_le_mul hw h₄ (norm_nonneg _) (by norm_num)
      unfold E w u
      nlinarith [mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left h₂ ha]

end Coupled

end Exciton
