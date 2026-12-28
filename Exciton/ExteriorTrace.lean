module

public import Exciton.ExteriorHeat

/-! Nonvanishing of the normalization and compatibility of the exact traces. -/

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

theorem force_weight (s : Finset T) : meanTrace (D.force s) ≠ 0 := by
  let v := D.baseConfig
  have hc : Cut (D.spinUnit v v) :=
    ⟨D.units_star _ _ _,by rw [D.spin_mul,ite_eq_left rfl]⟩
  have hu := sub_cut (D.force_cut s) hc (D.force_unit s v v)
  have hh := mass_mono (show (0:Mat (Fock Z)).IsHermitian by simp) hu
  rw [massOf,massOf,exp_zero,Matrix.one_mul,Matrix.one_mul,spinUnit,D.units_trace,Complex.one_re] at hh
  refine div_ne_zero ?_ (by positivity)
  intro ht
  rw [ht,Complex.zero_re] at hh
  norm_num at hh

omit [Fintype T] in
theorem force_factor {r : Finset T} (hd : Disjoint r s) :
    meanTrace (D.force (r ∪ s)) = meanTrace (D.force r) * meanTrace (D.force s) := by
  rw [D.force_union hd]
  exact (D.force_based r).separated (D.force_based s) hd

variable {D}
theorem MovesAs.all_trace (h : D.MovesAs M H) :
    (M * D.force univ).trace = H.trace := by
  rw [D.full_basis,Matrix.mul_sum,trace_sum]
  exact sum_congr rfl fun u _ => h.trace u u

theorem MovesAs.outside_trace (h : D.MovesAs M H) (hb : Based D.label sᶜ M)
    (e : Y ≃ D.Config) :
    (M * D.force sᶜ).trace * meanTrace (D.force s) = (Desk.pull e H).trace := by
  have he : (Desk.pull e H).trace = H.trace := e.sum_comp (fun u => H u u)
  have ht := (hb.times (D.force_based sᶜ)).separated (D.force_based s) disjoint_compl_left
  rw [Matrix.mul_assoc,← D.force_union disjoint_compl_left,
    show sᶜ ∪ s = univ by ext; simp] at ht
  rw [he,← h.all_trace]
  unfold meanTrace at *
  field_simp at ht ⊢
  exact ht.symm

theorem Transfer.trace (h : D.Transfer e s M J) :
    (M * D.force sᶜ).trace * meanTrace (D.force s) =
      J.trace / Fintype.card (Fock Z) := by
  induction h with
  | @split A B H ha hb hh =>
    rw [Matrix.mul_assoc,trace_kronecker,← hh.outside_trace hb e]
    have ht := ha.separated (hb.times (D.force_based sᶜ)) disjoint_compl_right
    unfold meanTrace at *
    have hd : (Fintype.card (Fock Z):ℂ) ≠ 0 := by positivity
    field_simp at ht ⊢
    linear_combination (D.force s).trace * ht
  | add _ _ ha hb =>
    rw [Matrix.add_mul,trace_add,trace_add,add_mul,ha,hb,add_div]
  | coeff z _ ha =>
    rw [Matrix.smul_mul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,mul_assoc,ha,mul_div_assoc]

end Embed.Layout

end Exciton
