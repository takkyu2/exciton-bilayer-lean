module

public import Exciton.Umber

/-! The charge bands and strictly positive adjacent transition coefficients fix entrywise conjugation. -/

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
variable {a c : T} {x y : Z}

omit [Fintype T] [DecidableEq T] in
theorem real_orthogonal (a : T) {i k : D.Spin a} (hk : k ≠ i) :
    D.unit a k k * bar (D.unit a i i) = 0 := by
  have hu := congrArg bar (D.size_unit a i i false)
  rw [bar_mul,D.bar_population,bar_csmul,map_natCast] at hu
  have he := Matrix.mul_assoc (D.unit a k k) (D.sizeAt a false) (bar (D.unit a i i))
  rw [D.unit_size,hu,Matrix.smul_mul,Matrix.mul_smul] at he
  have hn : (k.val:ℂ) ≠ i.val := by exact_mod_cast (show k.val ≠ i.val from fun h => hk (Subtype.ext h))
  exact (smul_eq_zero.mp (by rw [sub_smul,he,sub_self] :
    ((k.val:ℂ)-i.val) • (D.unit a k k * bar (D.unit a i i)) = 0)).resolve_left
      (sub_ne_zero.mpr hn)

omit [Fintype T] [DecidableEq T] in
theorem real_diagonal (a : T) (i : D.Spin a) :
    bar (D.unit a i i) = D.unit a i i := by
  have hh := congrArg bar (D.unit_in a i i)
  rw [bar_mul,D.bar_projection,← D.unit_proj,Matrix.sum_mul,sum_eq_single i] at hh
  · have he := congrArg Matrix.conjTranspose hh
    rw [conjTranspose_mul,← bar_adj,D.unit_star] at he
    have hv := congrArg bar hh
    rw [bar_mul,bar_bar] at hv
    exact he.symm.trans hv
  · exact fun _ _ h => D.real_orthogonal a h
  simp

omit [Fintype T] [DecidableEq T] in
theorem real_next (a : T) {i j : D.Spin a} (he : i.val = j.val+1) :
    bar (D.unit a i j) = D.unit a i j := by
  have hp := band_size i
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (D.piece a).X by omega)
  have hh := congrArg bar (D.bring a x i i j j)
  rw [bar_mul,bar_mul,D.real_diagonal,D.real_diagonal,show bar (D.portOp a x true) =
    D.portOp a x true from bar_ferry ..,D.bring,bar_csmul,
    Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (D.signal_pos a x he)).2.symm] at hh
  exact smul_right_injective _ (D.signal_pos a x he).ne' hh.symm

omit [Fintype T] [DecidableEq T] in
theorem real_ascending (a : T) (i j : D.Spin a) (n : ℕ) (hn : i.val = j.val+n) :
    bar (D.unit a i j) = D.unit a i j := by
  induction n generalizing i with
  | zero =>
    have he : i = j := Subtype.ext hn
    rw [he,D.real_diagonal]
  | succ n ih =>
    let k : D.Spin a := ⟨j.val+n,mem_Icc.mpr
      ⟨(band_lo j).trans (Nat.le_add_right _ _),by have := band_hi i; omega⟩⟩
    have he : D.unit a i k * D.unit a k j = D.unit a i j := by rw [D.unit_times,ite_eq_left rfl]
    rw [← he,bar_mul,D.real_next a (show i.val = k.val+1 from hn),ih k rfl]

omit [Fintype T] [DecidableEq T] in
theorem real_unit (a : T) (i j : D.Spin a) :
    bar (D.unit a i j) = D.unit a i j := by
  rcases le_total i.val j.val with h|h
  · rw [← D.unit_star a j i,bar_adj,D.real_ascending a j i (j.val-i.val) (by omega)]
  exact D.real_ascending a i j (i.val-j.val) (by omega)

omit [Fintype T] [DecidableEq T] in
theorem real_pair {J : Type} (a c : T) (e : D.Spin a × D.Spin c ≃ J) (M : Mat J) :
    bar (D.insertPair a c e M) = D.insertPair a c e (bar M) := by
  change bar (D.joinOp a c (M.submatrix e e)) = D.joinOp a c ((bar M).submatrix e e)
  simp only [joinOp,bar_sum,bar_csmul,bar_mul,D.real_unit,Matrix.submatrix_apply,bar_apply]

end Embed.Layout

end Exciton
