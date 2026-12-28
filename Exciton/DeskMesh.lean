module

public import Exciton.DeskSector
public import Exciton.DeskHeat
public import Exciton.PhaseMesh

/-! Projection at the measurement cut by a single finite Fourier variable on the original total-number lattice. -/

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

def selector (f : I → ℝ) (q : ℝ) (t : ℂ) :=
  diagonal (fun x => Complex.exp (((f x:ℂ)-q)*t*Complex.I))

theorem selector_sum (f : I → ℝ) (q : ℝ)
    (hf : ∀ x, ∃ a : ℤ, (a:ℝ) = f x - q ∧ a.natAbs < m) (H : Mat I) :
    ∑ j : Fin m, (selector f q (mesh m j) * H).trace = (m:ℂ) * fixedTrace f q H := by
  simp only [selector,trace,diag_apply,diagonal_mul,fixedTrace,Finset.sum_filter,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  obtain ⟨a,ha,hb⟩ := hf i
  have he : (a:ℂ) = (f i:ℂ)-q := by exact_mod_cast ha
  have hi : a=0 ↔ f i=q := by
    calc
      _ ↔ (a:ℝ) = 0 := Int.cast_eq_zero.symm
      _ ↔ _ := by rw [ha,sub_eq_zero]
  rw [← sum_mul,← he]
  change (∑ j : Fin m, Coupled.phase (mesh m j) a) * H i i = _
  rw [mesh_sum hb]
  simp [hi]

omit [(i : I) → Fintype (X i)] [(i : I) → DecidableEq (X i)] in
theorem tensor_sums {J : I → Type} [∀ i, Fintype (J i)] (A : ∀ i, J i → Mat (X i)) :
    ∑ u : Word J, tensor (fun i => A i (u i)) =
    tensor (fun i => ∑ j, A i j) := by
  ext x y
  simp only [Matrix.sum_apply,tensor_at]
  exact (Fintype.prod_sum (fun i j => A i j (x i) (y i))).symm

omit [DecidableEq I] [(i : I) → Fintype (X i)] [(i : I) → DecidableEq (X i)] in
theorem tensor_scale (A : (i : I) → Mat (X i)) (c : I → ℂ) :
    tensor (fun i => c i • A i) = (∏ i, c i) • tensor A := by
  ext x y
  simp only [tensor_at,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

def numberTag (f : (i : I) → X i → ℝ) (t : ℂ) (i : I) :=
  diagonal (fun x => Complex.exp ((f i x:ℂ) * t * Complex.I))

omit [DecidableEq I] [(i : I) → Fintype (X i)] in
theorem selector_tensor (f : (i : I) → X i → ℝ) (q : ℝ) (t : ℂ) :
    selector (fun p : Word X => ∑ i, f i (p i)) q t =
    Complex.exp (-(q*t*Complex.I)) • tensor (numberTag f t) := by
  unfold selector numberTag
  rw [tensor_diag]
  ext p u
  rw [diagonal_apply,Matrix.smul_apply,diagonal_apply]
  split
  · rw [smul_eq_mul,← Complex.exp_sum,← Complex.exp_add,← sum_mul,← sum_mul,Complex.ofReal_sum]
    congr 1
    ring
  simp

end Desk

end Exciton
