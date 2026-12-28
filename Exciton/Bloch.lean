module

public import Exciton.Pencil
public import Exciton.Pattern

/-! Uniform-gauge Bloch matrices. Each step in a given direction carries its own phase, including inside the cell. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
open Weak

variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

/-- A weighted translation. It is invertible in each direction separately. -/
def translation (w : Edge P → ℝ) (i : ι) : Mat (Point P) :=
  Matrix.of fun x y => if x = tip (y,i) then (w (y,i):ℂ) else 0

theorem translation_det {w : Edge P → ℝ} (hw : ∀ e, w e ≠ 0) (i : ι) :
    (translation w i).det ≠ 0 := by
  let V : Mat (Point P) := Matrix.of fun x y => if y = tip (x,i) then (w (x,i):ℂ)⁻¹ else 0
  apply Matrix.det_ne_zero_of_left_inverse (B := V)
  ext x y
  rw [Matrix.mul_apply,sum_eq_single (tip (x,i))]
  · by_cases h : x = y
    · subst y
      simp [translation,V,hw]
    have ht : tip (x,i) ≠ tip (y,i) := fun he => h (tip_inj i he)
    simp [translation,V,ht,h]
  · intro z _ hz
    simp [V,hz]
  simp

def bloch (w : Edge P → ℝ) (p : ι → ℂ) :=
  ∑ i, (p i • translation w i + conj (p i) • (translation w i)ᴴ)

omit [∀ i, NeZero (P i)] in
theorem bloch_hermitian (w : Edge P → ℝ) (p : ι → ℂ) : (bloch w p).IsHermitian := by
  rw [IsHermitian,bloch,conjTranspose_sum]
  exact sum_congr rfl fun i _ => by simp [add_comm]

/-- For every fixed transverse momentum and every energy the projection of the
level set onto the remaining phase has at most twice the cell volume many points. -/
theorem disperses {w : Edge P → ℝ} (hw : ∀ e, w e ≠ 0) (a : ι) (p : ι → ℂ) (E : ℂ) :
    ∃ T : Finset ℂ, T.card ≤ 2 * (∏ i, P i) ∧ ∀ u : ℂ, ‖u‖ = 1 →
      (bloch w (Function.update p a u) - E • 1).det = 0 → u ∈ T := by
  let R := (∑ i ∈ univ.erase a, (p i • translation w i + conj (p i) • (translation w i)ᴴ)) -
    E • (1 : Mat (Point P))
  obtain ⟨T,hT,h⟩ := pencil_roots (translation_det hw a) R
  rw [card_point] at hT
  refine ⟨T,hT,fun u hu he => h u hu ?_⟩
  rw [bloch,← add_sum_erase _ _ (mem_univ a),Function.update_self] at he
  unfold R
  rw [← add_sub_assoc]
  convert he using 4
  refine sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (mem_erase.mp hi).1]

theorem eigen_phases {w : Edge P → ℝ} (hw : ∀ e, w e ≠ 0) (a : ι) (p : ι → ℂ) (E : ℂ) :
    ∃ T : Finset ℂ, T.card ≤ 2 * (∏ i, P i) ∧ ∀ u : ℂ, ‖u‖ = 1 →
      ∀ v : Point P → ℂ, v ≠ 0 → bloch w (Function.update p a u) *ᵥ v = E • v → u ∈ T := by
  obtain ⟨T,hT,h⟩ := disperses hw a p E
  refine ⟨T,hT,fun u hu v hv he => h u hu ?_⟩
  by_contra hd
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero hd (by rw [sub_mulVec,he,smul_mulVec,one_mulVec,sub_self]))

theorem two_layers {w : Edge P → ℝ} {t h : ℝ} (hw : TwoValues w t h)
    (a : ι) (p : ι → ℂ) (E : ℂ) :
    ∀ σ ∈ ({-1,1} : Set ℝ), ∃ T : Finset ℂ, T.card ≤ 2 * (∏ i, P i) ∧ ∀ u : ℂ, ‖u‖ = 1 →
      ∀ v : Point P → ℂ, v ≠ 0 →
        bloch (σ • w) (Function.update p a u) *ᵥ v = E • v → u ∈ T := by
  intro σ hσ
  have hs : σ ≠ 0 := by rcases (show σ = -1 ∨ σ = 1 from hσ) with rfl|rfl <;> norm_num
  exact eigen_phases (fun e => mul_ne_zero hs (hw.pos e).ne') a p E

end Torus
end Exciton
