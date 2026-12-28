module

public import Exciton.Bridged

/-! The exact reduced inverse at zero energy commutes with every symmetry of the unperturbed Hamiltonian. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B C R : Mat I} {D : Mat J} {V : Matrix I J ℂ}


def diagFun (h : A.IsHermitian) (f : ℂ → ℂ) :=
  let W := h.eigenvectorUnitary.val
  W * diagonal (fun i => f (h.eigenvalues i)) * Wᴴ

def green (h : A.IsHermitian) := diagFun h (·⁻¹)

theorem diagFun_mul (h : A.IsHermitian) (f g : ℂ → ℂ) :
    diagFun h f * diagFun h g = diagFun h (fun x => f x * g x) := by
  let W := h.eigenvectorUnitary.val
  have hw : Wᴴ * W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  unfold diagFun
  dsimp only
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ,← Matrix.mul_assoc Wᴴ,hw,
    one_mul,← Matrix.mul_assoc (diagonal _),diagonal_mul_diagonal,Matrix.mul_assoc]

theorem diagFun_commutes (h : A.IsHermitian) (f : ℂ → ℂ) (hc : Commute A B) :
    Commute (diagFun h f) B := by
  let W := h.eigenvectorUnitary.val
  let d := fun i => (h.eigenvalues i:ℂ)
  have hl : Wᴴ * W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hr : W * Wᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  let T := Wᴴ * B * W
  have hA : A = W * diagonal d * Wᴴ := h.spectral_theorem
  have hb : B = W * T * Wᴴ := by
    simp only [T,← Matrix.mul_assoc,hr,one_mul]
    rw [Matrix.mul_assoc,hr,mul_one]
  have ht : diagonal d * T = T * diagonal d := by
    have he := congrArg (fun C => Wᴴ * C * W) hc.eq
    simp only [hA,← Matrix.mul_assoc,hl,one_mul] at he
    rw [Matrix.mul_assoc _ Wᴴ W,hl,mul_one] at he
    simpa only [T,Matrix.mul_assoc] using he
  have hs : diagonal (fun i => f (d i)) * T = T * diagonal (fun i => f (d i)) := by
    ext i j
    rw [diagonal_mul,mul_diagonal,mul_comm]
    have he := congrArg (fun M => M i j) ht
    simp only [diagonal_mul,mul_diagonal] at he
    by_cases hz : T i j = 0
    · rw [hz,zero_mul,zero_mul]
    rw [mul_comm (d i)] at he
    rw [mul_left_cancel₀ hz he]
  change W * diagonal (fun i => f (d i)) * Wᴴ * B = B * (W * diagonal (fun i => f (d i)) * Wᴴ)
  rw [hb]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ,hl,one_mul,← Matrix.mul_assoc Wᴴ,hl,one_mul,
    ← Matrix.mul_assoc (diagonal _),hs,Matrix.mul_assoc]

theorem green_eq (h : A.IsHermitian) : green h * A * A = A := by
  have he : A = diagFun h id := h.spectral_theorem
  calc
    _ = green h * diagFun h id * diagFun h id := by rw [← he]
    _ = _ := by
      rw [green,diagFun_mul,diagFun_mul,show (fun z : ℂ => z⁻¹*id z*id z) = id by
        funext z; simp only [id_eq]; by_cases hz : z = 0 <;> simp [hz]]
      exact he.symm

theorem green_on (h : A.IsHermitian) (ht : Through V A D) (hu : IsUnit D) :
    Through V (green h) D⁻¹ := by
  have hp : green h * (V * (D*D)) = V * D := by
    rw [← (ht.mul ht),← Matrix.mul_assoc,← Matrix.mul_assoc,green_eq,ht]
  have hi := mul_nonsing_inv D ((isUnit_iff_isUnit_det _).mp hu)
  have hj := congrArg (fun M : Matrix I J ℂ => M * D⁻¹) hp
  simp only [Matrix.mul_assoc,hi,Matrix.mul_one] at hj
  have hk := congrArg (fun M : Matrix I J ℂ => M * D⁻¹) hj
  simpa only [Through,Matrix.mul_assoc,hi,Matrix.mul_one] using hk


end Virtual

end Exciton
