module

public import Exciton.CoupledDegree

/-! An exact selection rule for the harmonics of a marked time slice. -/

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

variable {ι : Type} [Fintype ι] {τ σ y : ι → ℝ} {F : (ι → ℂ) → ℂ}

variable [DecidableEq ι] {l : List ι} {x : ι → Letter}
variable {p q : ℤ} {K L : Mat (Pair n)}

def spanOf (n : ℕ) := Finset.Icc (-(2*(n:ℤ))) (2*n)

theorem Degree.range (h : Degree K p) (i j : Pair n) (he : K i j ≠ 0) :
    p = (level i:ℤ) - level j := by
  have hM : mag n = diagonal (fun i : Pair n => (level i:ℂ) - n) := by
    ext i j
    rw [mag_entry,diagonal_apply]
    rfl
  have hh := congrArg (fun A : Mat (Pair n) => A i j) h
  change bracket (mag n) K i j = ((p:ℝ) • K) i j at hh
  rw [hM,bracket_def,Matrix.sub_apply,diagonal_mul,mul_diagonal,← Complex.coe_smul,
    Matrix.smul_apply,smul_eq_mul,Complex.ofReal_intCast] at hh
  have hc : (p:ℂ) = (level i:ℂ) - level j := by
    apply mul_right_cancel₀ he
    rw [← hh]
    ring
  exact_mod_cast hc

theorem Degree.large (h : Degree K p) (he : p ∉ spanOf n) : K = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  by_contra hh
  apply he
  rw [h.range i j hh]
  simp only [spanOf,mem_Icc,level]
  omega

omit [DecidableEq ι] [Fintype ι] in
theorem string_grade (n : ℕ) (v g κ : ℝ) (x : ι → Letter) (l : List ι) (u : ι → ℂ) :
    Degree (string n v g κ x l u) ((l.map fun i => (x i).charge).sum) := by
  induction l with
  | nil =>
    rw [show string n v g κ x [] u = 1 by simp [string,row],List.map_nil,List.sum_nil]
    exact Degree.zero (Commute.one_right _)
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,string,row_cons]
    exact (((x i).grade n κ).unchanged (((gas_mag n v g).smul_right _).exp_right)).mul ih

theorem string_off (hl : Whole l) (x : ι → Letter) (u : ι → ℂ)
    (hk : Commute (mag n) K) (hp : p ≠ -degreeOf x) :
    (K * wave n κ p * string n v g κ x l u).trace = 0 := by
  have he := ((Degree.zero hk).mul (wave_degree n κ p)).mul (string_grade n v g κ x l u)
  rw [hl.sum,zero_add] at he
  exact he.off (by rw [Ne,← eq_neg_iff_add_eq_zero]; exact hp)

def phase (θ : ℂ) (m : ℤ) := Complex.exp (m*θ*Complex.I)

def rotor (n : ℕ) (κ : ℝ) (θ : ℂ) : Mat (Pair n) :=
  ∑ p ∈ spanOf n, phase θ (-p) • wave n κ p

theorem select (hl : Whole l) (x : ι → Letter) (u : ι → ℂ)
    (hk : Commute (mag n) K) (θ : ℂ) :
    (K * rotor n κ θ * string n v g κ x l u).trace =
      phase θ (degreeOf x) *
        (K * wave n κ (-degreeOf x) * string n v g κ x l u).trace := by
  simp only [rotor,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul]
  rw [sum_eq_single (-degreeOf x)]
  · rw [neg_neg]
  · intro p _ hp
    rw [string_off hl x u hk hp,mul_zero]
  intro hp
  rw [(wave_degree n κ _).large hp,Matrix.mul_zero,Matrix.zero_mul,trace_zero,mul_zero]

end Coupled

end Exciton
