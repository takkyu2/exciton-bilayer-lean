module

public import Exciton.CargoUnit
public import Exciton.OutsidePopulation

/-! Absolute local bounds on both number sources, before projection. -/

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
open Defect Coupled Desk
open scoped Kronecker
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {e : Y ≃ D.Config} {H K : Mat D.Config} {A B : Mat (Fock Z)}
    {J L : Mat (Fock Z × Y)}
variable {k : ℕ} {a c : T} {z w : ℂ} {ι' : Type} {H' : ι' → Mat (Fock Z)}

omit [Fintype T] [DecidableEq T] in
theorem size_norm (ha : Fintype.card (D.piece a).X ≤ k) (b : Bool) :
    ‖D.sizeAt a b‖ ≤ k := by
  rw [← D.resident_matrix,Defect.levels,l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun v => ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold resident; positivity)]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => ?_).trans ?_
  · split <;> split <;> norm_num
  simpa using (Nat.cast_le.mpr ha : (Fintype.card (D.piece a).X:ℝ) ≤ k)

omit [Fintype T] [DecidableEq T] in
theorem island_norm (ha : Fintype.card (D.piece a).X ≤ k) (hz : ‖z‖+‖w‖ ≤ C) :
    ‖D.islandSource a z w‖ ≤ 2*C*k := by
  rw [islandSource]
  refine (norm_sub_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,norm_smul,norm_one,mul_one,norm_div,norm_mul,Complex.norm_natCast,
    Complex.norm_ofNat]
  have hp := mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α:=ℝ) k)
  have hc := mul_le_mul ((norm_add_le z w).trans hz)
    (Nat.cast_le.mpr ha : (Fintype.card (D.piece a).X:ℝ) ≤ k) (Nat.cast_nonneg _)
    ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hz)
  nlinarith [mul_le_mul_of_nonneg_left (D.size_norm ha false) (norm_nonneg z),
    mul_le_mul_of_nonneg_left (D.size_norm ha true) (norm_nonneg w),
    mul_nonneg (norm_nonneg (z+w)) (Nat.cast_nonneg (α:=ℝ) (Fintype.card (D.piece a).X))]

omit [Fintype T] [DecidableEq T] in
theorem sub_norm (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hz : ‖z‖+‖w‖ ≤ C)
    (s : Finset T) : ‖D.subSource s z w‖ ≤ s.card*(2*C*k) := by
  refine (norm_sum_le ..).trans ((sum_le_sum fun i _ => D.island_norm (hk i) hz).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem magnet_bound (ha : Fintype.card (D.piece a).X ≤ k) (σ : D.Config) :
    |D.magnetAt a σ| ≤ k := by
  have hu : ((σ a).val:ℝ) ≤ Fintype.card (D.piece a).X := by
    exact_mod_cast (mem_Icc.mp (σ a).property).2.trans (card_le_univ _)
  rw [magnetAt,abs_le]
  have ht : (Fintype.card (D.piece a).X:ℝ) ≤ k := by exact_mod_cast ha
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (σ a).val]

omit [Fintype Z] [DecidableEq Z] in
theorem spin_source_norm (e : Y ≃ D.Config)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hz : ‖z‖ ≤ C) (s : Finset T) :
    ‖Desk.pull e (D.spinSource s z)‖ ≤ s.card*(C*k) := by
  have hp := (norm_nonneg _).trans hz
  have he : Desk.pull e (D.spinSource s z) = Desk.field
      (fun i => ∑ a ∈ s, D.magnetAt a (e i)) z := by
    ext u v
    simp [Desk.pull_apply,spinSource,Desk.field,diagonal_apply,e.injective.eq_iff]
  rw [he,Desk.field,l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm]
  refine mul_le_mul hz ?_ (abs_nonneg _) hp
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ =>
    D.magnet_bound (hk a) (e i)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

end Embed.Layout

end Exciton
