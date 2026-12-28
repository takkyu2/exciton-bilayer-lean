module

public import Exciton.FlintTurn

/-! Every ground transition carries the sum of the two exact fermionic populations. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton.Flint
set_option backward.isDefEq.respectTransparency false

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion Layout Defect Desk
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y : Type}

variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {U β : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {a c : T} {i : ι}
    {θ : R → ℝ} {V : ι → Mat (Fock Z)} {s : Finset T} {F I : Finset ι}
variable (D : Layout T Z U) (u : T → ℝ)

def physical (x : Fock Z) := ∑ a, u a * (D.resident a false x + D.resident a true x)

def spin (σ : D.Config) := ∑ a, u a * (2 * (σ a).val)

omit [Fintype T] [DecidableEq T] in
theorem invariant {M : Mat (Fock Z)} {b : Bool} {x y : Fock Z}
    (h : Commute M (D.sizeAt a b)) (he : M x y ≠ 0) :
    D.resident a b x = D.resident a b y := by
  rw [← D.resident_matrix] at h
  have hx := congrArg (fun L => L x y) h.eq
  rw [Defect.levels,mul_diagonal,diagonal_mul,mul_comm (M x y)] at hx
  exact Complex.ofReal_injective (mul_right_cancel₀ he hx.symm)

omit [DecidableEq T] in
theorem fixed {M : Mat (Fock Z)} (h : ∀ a b, Commute M (D.sizeAt a b)) :
    rotate (physical D u) M = M := by
  apply steady
  intro i j he
  exact sum_congr rfl fun a _ => by
    rw [invariant D (h a false) he,invariant D (h a true) he]

omit [Fintype T] [DecidableEq T] in
theorem band_index {i j : D.Spin a} {x y : Fock Z} (he : D.unit a i j x y ≠ 0)
    (b : Bool) : D.resident a b x = i.val ∧ D.resident a b y = j.val := by
  have hx := congrArg (fun L => L x y) (D.size_unit a i j b)
  have hy := congrArg (fun L => L x y) (D.unit_size a i j b)
  rw [← D.resident_matrix,Defect.levels,diagonal_mul,Matrix.smul_apply,smul_eq_mul] at hx
  rw [← D.resident_matrix,Defect.levels,mul_diagonal,Matrix.smul_apply,smul_eq_mul,
    mul_comm (D.unit a i j x y)] at hy
  exact ⟨by exact_mod_cast mul_right_cancel₀ he hx,by exact_mod_cast mul_right_cancel₀ he hy⟩

omit [DecidableEq T] in
theorem transition (a : T) (i j : D.Spin a) : rotate (physical D u) (D.unit a i j) =
    Virtual.phase (2*u a * (j.val-i.val:ℝ)) • D.unit a i j := by
  apply scalar
  intro x y he
  rw [physical,physical,← sum_sub_distrib,sum_eq_single a]
  · rw [(band_index D he false).1,(band_index D he false).2,
      (band_index D he true).1,(band_index D he true).2]
    ring
  · intro c _ hn
    have hh (b) : D.resident c b x = D.resident c b y :=
      invariant D (D.remote_size hn.symm (atom (D.piece a).positive i j) b) he
    rw [hh false,hh true,sub_self]
  simp

omit [Fintype Z] [DecidableEq Z] in
theorem change (a : T) (i j : D.Spin a) : rotate (spin D u) (D.nextSpin a i j) =
    Virtual.phase (2*u a * (j.val-i.val:ℝ)) • D.nextSpin a i j := by
  apply scalar
  intro x y he
  have hh : j = y a ∧ D.put y a i = x := by
    by_contra hn
    simp [nextSpin,hn] at he
  obtain ⟨rfl,rfl⟩ := hh
  rw [spin,spin,← sum_sub_distrib,sum_eq_single a]
  · simp [put]; ring
  · intro c _ hn
    simp [put,hn]
  simp

end Exciton.Flint
