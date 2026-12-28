module

public import Exciton.SpinGap

/-! The spectral inverse removes precisely the low multiplet and inverts the whole complement. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B C P Q R S : Mat I} {D : Mat J} {W : Matrix I J ℂ} {G : Mat K}
    {Y : Matrix K L ℂ} {γ ρ : ℝ}

theorem green_full (ha : A.IsHermitian) :
    green ha * A * green ha = green ha := by
  have hid : A = diagFun ha id := ha.spectral_theorem
  let f : ℂ → ℂ := (·⁻¹)
  have he : (fun x => (f x * id x) * f x) = f := by
    funext z
    dsimp [f]
    by_cases hz : z = 0
    · simp [hz]
    rw [inv_mul_cancel₀ hz,one_mul]
  calc
    _ = green ha * diagFun ha id * green ha := congrArg (fun T => green ha * T * green ha) hid
    _ = green ha := by rw [green,diagFun_mul,diagFun_mul,he]

theorem Gapped.green_kills (h : Gapped A W γ) : green h.adj * W = 0 := by
  have hc := diagFun_commutes h.adj (·⁻¹) (Commute.refl A)
  change Commute (green h.adj) A at hc
  calc
    _ = (green h.adj * A * green h.adj) * W := by rw [green_full]
    _ = 0 := by rw [Matrix.mul_assoc (green _) A,← hc.eq,Matrix.mul_assoc,Matrix.mul_assoc,
      h.low,Matrix.mul_zero,Matrix.mul_zero]

theorem Gapped.green_id (h : Gapped A W γ) : green h.adj * A = 1 - W * Wᴴ := by
  have hc : Commute (green h.adj) A := diagFun_commutes h.adj (·⁻¹) (Commute.refl A)
  have he : A * (1-green h.adj*A) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← hc.eq,green_eq,sub_self]
  have hz : Wᴴ * green h.adj = 0 := by
    simpa only [conjTranspose_mul,(green_hermitian _).eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose h.green_kills
  have hf : W * Wᴴ * (1 - green h.adj * A) = 1 - green h.adj * A := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec]
    apply h.spans
    rw [mulVec_mulVec,he,zero_mulVec]
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc W,← Matrix.mul_assoc Wᴴ,hz,
    Matrix.zero_mul,Matrix.mul_zero,sub_zero] at hf
  rw [hf,sub_sub_cancel]

theorem Gapped.id_green (h : Gapped A W γ) : A * green h.adj = 1 - W * Wᴴ := by
  have hc : Commute (green h.adj) A := diagFun_commutes h.adj (·⁻¹) (Commute.refl A)
  rw [← hc.eq,h.green_id]


end Virtual

end Exciton
