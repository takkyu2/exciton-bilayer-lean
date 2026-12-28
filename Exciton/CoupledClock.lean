module

public import Exciton.CoupledRms

/-! Evaluation of a time rotation in the energy basis. -/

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

def evol (H : Mat I) (z : ℂ) := exp (z • H)
def turn (H A : Mat I) (t : ℝ) := evol H (t*Complex.I) * A * evol H (-(t*Complex.I))
def entry (h : H.IsHermitian) (z : ℂ) : Mat I :=
  diagonal fun i => Complex.exp (z*(h.eigenvalues i:ℂ))

theorem evol_through (h : H.IsHermitian) (z : ℂ) :
    evol H z * h.eigenvectorUnitary.val = h.eigenvectorUnitary.val * entry h z ∧
    h.eigenvectorUnitary.valᴴ * evol H z = entry h z * h.eigenvectorUnitary.valᴴ := by
  let V := h.eigenvectorUnitary.val
  let L := diagonal fun i => (h.eigenvalues i:ℂ)
  have he : H = V * L * Vᴴ := h.spectral_theorem
  have hu : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have ht : Through V H L := by rw [Through,he,Matrix.mul_assoc,hu,Matrix.mul_one]
  have hs : Through Vᴴ L H := by
    rw [Through,he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hd : exp (z • L) = entry h z := by
    rw [show z • L = diagonal (fun i => z*(h.eigenvalues i:ℂ)) by
      ext i j; by_cases hh : i=j <;> simp [L,hh],Cold.exp_entries]
    rfl
  have hx := (ht.smul z).exp
  have hy := (hs.smul z).exp
  rw [Through,hd] at hx hy
  exact ⟨hx,hy.symm⟩

theorem turn_entry (h : H.IsHermitian) (A : Mat I) (t : ℝ) (j i : I) :
    Cold.rotate h (turn H A t) j i =
      Complex.exp (t*Complex.I*((h.eigenvalues j:ℂ)-h.eigenvalues i)) * Cold.rotate h A j i := by
  let V := h.eigenvectorUnitary.val
  let z : ℂ := t*Complex.I
  have hx : Vᴴ * evol H z = entry h z * Vᴴ := (evol_through h z).2
  have hy : evol H (-z) * V = V * entry h (-z) := (evol_through h (-z)).1
  change (Vᴴ * (evol H z * A * evol H (-z)) * V) j i =
    Complex.exp (z*((h.eigenvalues j:ℂ)-h.eigenvalues i)) * (Vᴴ*A*V) j i
  rw [← Matrix.mul_assoc Vᴴ,← Matrix.mul_assoc Vᴴ,hx,Matrix.mul_assoc _ (evol H (-z)),
    hy,← Matrix.mul_assoc,Matrix.mul_assoc (entry h z),Matrix.mul_assoc (entry h z)]
  rw [mul_sub,sub_eq_add_neg,Complex.exp_add]
  simp only [entry,mul_diagonal,diagonal_mul,neg_mul]
  ring

end Coupled

end Exciton
