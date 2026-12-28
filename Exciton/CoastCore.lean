module

public import Exciton.CoastSets

/-! Disjoint marked regions have additive generators and multiplicative residual weights. -/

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
variable {s' r' : Finset T} {F' I' : Finset ι}

omit [Fintype ι] [Fintype T] in
theorem core_union (hd : Disjoint s s') (hs : footprint G F ⊆ s) (hs' : footprint G F' ⊆ s')
    (hi : I ⊆ F) (hi' : I' ⊆ F') (V : ι → Mat (Fock Z)) (β t : ℝ) :
    D.contactCore G V (F ∪ F') (I ∪ I') β t =
      D.contactCore G V F I β t + D.contactCore G V F' I' β t := by
  have hf := footprint_disjoint hd hs hs'
  rw [contactCore,footprint_union,sum_union (hd.mono hs hs'),sum_union (hf.mono hi hi'),
    joint_sdiff hf hi hi',gain,sum_union (hf.mono sdiff_subset sdiff_subset),contactCore,
    contactCore,gain,gain]
  simp only [smul_add]
  abel

omit [Fintype T] in
theorem cloud_union (hd : Disjoint r r') (β : ℝ) :
    D.cloud β (r ∪ r') = D.cloud β r * D.cloud β r' := by
  induction r using Finset.induction_on with
  | empty => simp
  | @insert a r ha ih =>
    obtain ⟨he,hd'⟩ := disjoint_insert_left.mp hd
    rw [insert_union,D.cloud_add (by simp [ha,he]),D.cloud_add ha,ih hd',Matrix.mul_assoc]

omit [Fintype ι] in
theorem residue_union (hd : Disjoint s s') (hs : footprint G F ⊆ s) (hs' : footprint G F' ⊆ s')
    (hr : r ⊆ s) (hr' : r' ⊆ s') (β : ℝ) :
    D.residueAt β ((s ∪ s') \ footprint G (F ∪ F')) (r ∪ r') =
    D.residueAt β (s \ footprint G F) r * D.residueAt β (s' \ footprint G F') r' := by
  have hu : ((s ∪ s') \ footprint G (F ∪ F')) \ (r ∪ r') =
      ((s \ footprint G F) \ r) ∪ ((s' \ footprint G F') \ r') := by
    rw [footprint_union,sdiff_sdiff_left,union_union_union_comm,
      joint_sdiff hd (union_subset hs hr) (union_subset hs' hr'),sdiff_sdiff_left,sdiff_sdiff_left]
  have ht : (s \ footprint G F) \ r ⊆ s := sdiff_subset.trans sdiff_subset
  have ht' : (s' \ footprint G F') \ r' ⊆ s' := sdiff_subset.trans sdiff_subset
  have hc := (D.cloud_based r' β).commute (D.force_based _) (hd.symm.mono hr' ht)
  rw [residueAt,hu,D.cloud_union (hd.mono hr hr'),D.force_union (hd.mono ht ht'),
    residueAt,residueAt,Matrix.mul_assoc,← Matrix.mul_assoc (D.cloud β r'),hc.eq]
  simp only [Matrix.mul_assoc]

end Embed.Layout

end Exciton
