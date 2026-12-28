module

public import Exciton.Joint
public import Exciton.Levels

/-! An eigenvalue that moves less than the gap stays at the bottom. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Magnet
open scoped ComplexOrder ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {A B D : Mat I} {W : ℝ → Mat I}
  {c s t g r : ℝ} {v : I → ℂ}


theorem find_level (h : A.IsHermitian) (hv : v ≠ 0) (he : A *ᵥ v = c • v) :
    ∃ i, h.eigenvalues i = c := by
  let V := h.eigenvectorUnitary.val
  have hl : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hr : V * Vᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  let u := Vᴴ *ᵥ v
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hn
    have hu : u = 0 := funext hn
    apply hv
    rw [← one_mulVec v,← hr,← mulVec_mulVec,show Vᴴ *ᵥ v = 0 from hu,mulVec_zero]
  let d := fun i => (h.eigenvalues i:ℂ)
  have hh : A = V * diagonal d * Vᴴ := h.spectral_theorem
  have ht : diagonal d *ᵥ u = c • u := by
    have hj := congrArg (Vᴴ *ᵥ ·) he
    rwa [hh,mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,hl,one_mul,← mulVec_mulVec,
      Matrix.mulVec_smul] at hj
  have hc := congrFun ht i
  rw [mulVec_diagonal,Pi.smul_apply,Complex.real_smul] at hc
  exact ⟨i,Complex.ofReal_injective (mul_right_cancel₀ hi hc)⟩

variable [Nonempty I]

theorem bottom_scale (h : A.IsHermitian) (hr : 0 < r) (h' : (r • A).IsHermitian) :
    bottom h' = r * bottom h := by
  obtain ⟨w,hw,he⟩ := choose_ground h
  have hp := (lowest_psd h).smul hr.le
  rw [smul_sub,smul_smul] at hp
  exact le_antisymm (minimum_le h' hw (by rw [smul_mulVec,he,smul_smul])) (lower_of_shift h' hp)

theorem bottom_step (h : A.IsHermitian) (hd : D.IsHermitian) (hs : 0 ≤ s)
    (k : B.IsHermitian) (he : B = A + s • D) :
    bottom h + s * bottom hd ≤ bottom k := by
  have hp := (lowest_psd h).add ((lowest_psd hd).smul hs)
  apply lower_of_shift
  rw [he,add_smul]
  rw [smul_sub,smul_smul] at hp
  convert hp using 1
  abel

theorem hold_level (h : A.IsHermitian) (hv : v ≠ 0) (he : A *ᵥ v = c • v)
    (hg : Isolated h g) (hn : c < bottom h + g) : bottom h = c := by
  obtain ⟨i,hi⟩ := (lowest h).1
  obtain ⟨j,hj⟩ := find_level h hv he
  have hp := minimum_le h hv he
  rw [← hi,← hj,hg i j (by linarith) (by linarith)]

end Exciton.Cold
