module

public import Exciton.DeskSource

/-! Shifted number quadrature on a grid wider than the exact charge range. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open Cold Embed
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {a b i j : I}
    {A B : (i : I) → Mat (X i)}

open Coupled
variable {m : ℕ}
open Magnet Glide
variable {n : ℕ} {f : I → ℝ} {H K : Mat I} {q R x : ℝ} {z : ℂ}

theorem sampled (hR : 1 ≤ R) {p : ℤ} (hp : p.natAbs < 2*n+1) (x : ℝ) :
    ∑ j : Grid n, Complex.exp ((p:ℂ)*((x+sample R j*Complex.I)/(R:ℂ))) =
      if p=0 then ((2*n+1:ℕ):ℂ) else 0 := by
  let c := (x:ℂ)/R - (n:ℂ) * (2 * Real.pi / ((2*n+1:ℕ):ℂ))*Complex.I
  have he (j : Grid n) :
      Complex.exp ((p:ℂ)*((x+sample R j*Complex.I)/(R:ℂ))) =
        Complex.exp (p*c) * phase (mesh _ j) p := by
    rw [phase,← Complex.exp_add]
    congr 1
    have hr : (R:ℂ) ≠ 0 := by exact_mod_cast (by linarith : R ≠ 0)
    have hn : (2:ℂ)*n+1 ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
    unfold c mesh sample Glide.scale
    push_cast
    field_simp
    ring
  simp only [he,← mul_sum,mesh_sum hp]
  split <;> simp_all

omit [DecidableEq I] in
theorem extract_charge (hR : 1 ≤ R)
    (hf : ∀ i, ∃ a : ℤ, (a:ℝ) = f i - q ∧ a.natAbs < 2*n+1) (H : Mat I) (x : ℝ) :
    atoms (reading f q R H) n R x = ((2*n+1:ℕ):ℂ) * fixedTrace f q H := by
  rw [atoms,fixedTrace,Finset.sum_filter,Finset.mul_sum]
  simp only [reading]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  obtain ⟨a,ha,hb⟩ := hf i
  have he : (a:ℂ) = (f i:ℂ)-q := by exact_mod_cast ha
  have hi : a=0 ↔ f i=q := by
    calc
      _ ↔ (a:ℝ) = 0 := Int.cast_eq_zero.symm
      _ ↔ _ := by rw [ha,sub_eq_zero]
  rw [← sum_mul,← he,sampled hR hb]
  simp [hi]

end Desk

end Exciton
