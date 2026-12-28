module

public import Exciton.EncloseLevels

/-! The two exact particle coordinates on complementary regions. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)

open Defect Coupled
variable {a : T}

omit [Fintype T] [DecidableEq T] in
theorem size_based (ha : a ∈ s) (b : Bool) : Based D.label s (D.sizeAt a b) :=
  Based.piece (D.piece a).injective (D.covers (e:=id) ha) (Or.inl (mass_counts _ _))

def enclosed (s : Finset T) (b : Bool) (i : Fock Z) := ∑ a ∈ s, D.resident a b i

omit [Fintype T] [DecidableEq T] [Fintype Z] in
theorem enclosed_add (s : Finset T) (b : Bool) (i : Fock Z) :
    D.enclosed s b i + D.remaining s b i = (kind b i:ℝ) := by
  unfold remaining enclosed
  ring

omit [Fintype T] [DecidableEq T] in
theorem enclosed_based (s : Finset T) (b : Bool) :
    Based D.label s (Defect.levels (D.enclosed s b)) := by
  have he : Defect.levels (D.enclosed s b) = ∑ a ∈ s, D.sizeAt a b := by
    simp_rw [← D.resident_matrix]
    ext i j
    by_cases h : i = j <;> simp [Defect.levels,enclosed,Matrix.sum_apply,h]
  rw [he]
  exact Based.sum _ fun _ ha => D.size_based ha _

theorem remaining_based (s : Finset T) (b : Bool) :
    Based D.label sᶜ (Defect.levels (D.remaining s b)) := by
  rw [D.remaining_matrix]
  exact Based.sum _ fun _ ha => D.size_based (mem_compl.mpr (mem_sdiff.mp ha).2) _

theorem outside_based (s : Finset T) (f : ℝ → ℝ → ℝ) :
    Based D.label sᶜ (D.fieldOut s f) :=
  (D.remaining_based s false).joint_levels (D.remaining_based s true) (fun x y => f x y)

theorem outside_force_comm (s r : Finset T) (f : ℝ → ℝ → ℝ) :
    Commute (D.force r) (D.fieldOut s f) := by
  have hc (b : Bool) : Commute (D.force r) (Defect.levels (D.remaining s b)) := by
    rw [D.remaining_matrix]
    exact Commute.sum_right _ _ _ fun c _ =>
      (D.force_comm fun a _ => (D.proj_size a c b).symm).symm
  show _ * _ = _ * _
  ext i j
  rw [fieldOut,Defect.levels,mul_diagonal,diagonal_mul,mul_comm]
  by_cases he : D.force r i j = 0
  · simp [he]
  have ht (b : Bool) : D.remaining s b j = D.remaining s b i := by
    have hh := congrArg (fun M => M i j) (hc b).eq
    rw [Defect.levels,mul_diagonal,diagonal_mul,mul_comm] at hh
    exact Complex.ofReal_injective (mul_right_cancel₀ he hh)
  rw [ht,ht true]

end Embed.Layout

end Exciton
