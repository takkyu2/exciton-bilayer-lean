module

public import Exciton.PassageBound
public import Exciton.FerrySwitch

/-! The interior contains all marked edges. The remaining exterior carries exactly its low-band projection. -/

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

omit [Fintype ι] [Fintype T] in
theorem on_ends (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ) (i : ι) :
    Based D.label (G.ends i) (D.second G (bundle α g θ) i) := by
  rw [D.site_form hr (hθ.color i) (hθ.phase i),joinOp]
  refine Based.sum _ fun _ _ => Based.sum _ fun _ _ => Based.coeff _ (Based.times ?_ ?_)
  · exact D.unit_based (e:=id) (by simp [Links.ends]) _ _
  exact D.unit_based (e:=id) (by simp [Links.ends]) _ _

omit [Fintype ι] [Fintype T] in
theorem gain_based (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hs : footprint G J ⊆ s) (x : ℝ) :
    Based D.label s (D.gain G (bundle α g θ) x J) := by
  exact (Based.sum _ fun i hi => (D.on_ends hr hθ i).mono
    (fun _ h => hs (mem_biUnion.mpr ⟨i,hi,h⟩))).real _

omit [Fintype ι] [Fintype T] in
theorem core_based (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hs : footprint G F ⊆ s) (hi : I ⊆ F) (β t : ℝ) :
    Based D.label s (D.contactCore G (bundle α g θ) F I β t) := by
  refine Based.plus (Based.real (Based.plus ?_ (Based.real ?_ _)) _) (D.gain_based hr hθ ?_ _)
  · exact Based.sum _ fun a ha => D.A_based (e:=id) (hs ha)
  · exact Based.sum _ fun i h => D.bundle_based (e:=id) hr
      (fun _ he => hs (mem_biUnion.mpr ⟨i,hi h,he⟩)) _
  intro a ha
  obtain ⟨i,h,he⟩ := mem_biUnion.mp ha
  exact hs (mem_biUnion.mpr ⟨i,(mem_sdiff.mp h).1,he⟩)

omit [Fintype T] in
theorem force_union {u v : Finset T} (hd : Disjoint u v) :
    D.force (u ∪ v) = D.force u * D.force v := by
  induction v using Finset.induction_on with
  | empty => rw [union_empty,D.force_empty,Matrix.mul_one]
  | @insert a v ha ih =>
    obtain ⟨hu,hv⟩ := disjoint_insert_right.mp hd
    rw [union_insert,D.force_insert (by simp [hu,ha] : a ∉ u ∪ v),
      D.force_insert ha,ih hv,Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem residue_split (hs : footprint G F ⊆ s) (hr : r ⊆ s) (β : ℝ) :
    D.residueAt β (footprint G F)ᶜ r =
    D.residueAt β (s \ footprint G F) r * D.force sᶜ := by
  have hh : (footprint G F)ᶜ \ r = ((s \ footprint G F) \ r) ∪ sᶜ := by
    ext a
    have hf : a ∈ footprint G F → a ∈ s := fun h => hs h
    have he : a ∈ r → a ∈ s := fun h => hr h
    simp only [mem_sdiff,mem_compl,mem_union]
    tauto
  have hd : Disjoint ((s \ footprint G F) \ r) sᶜ :=
    disjoint_left.mpr fun _ ha he => mem_compl.mp he (mem_sdiff.mp (mem_sdiff.mp ha).1).1
  rw [residueAt,hh,D.force_union hd,← Matrix.mul_assoc,residueAt]

omit [Fintype T] in
theorem residue_based {u : Finset T} (hr : r ⊆ s) (β : ℝ) :
    Based D.label s (D.residueAt β (s \ u) r) :=
  ((D.cloud_based r β).mono hr).times
    ((D.force_based _).mono (sdiff_subset.trans sdiff_subset))

def bondCost (d : ℕ) (b γ x : ℝ) := Real.exp (2 * (2*(d:ℝ))) * (|x| * (b^2/γ))

omit [Fintype ι] [Fintype T] in
theorem gain_price (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hg : D.uniform γ) (hv : Bound α g b) (J : Finset ι) (x : ℝ) (d : ℕ) :
    Overlay D.label d (D.gain G (bundle α g θ) x J) (J.card * bondCost d b γ x) := by
  let W := bundle α g θ
  refine ⟨↥J,inferInstance,fun i => G.ends i.val,fun i => (-x) • D.second G W i.val,
    ?_,fun i => (D.on_ends hr hθ i.val).real _,?_⟩
  · rw [gain,Finset.smul_sum]
    exact (Finset.sum_attach J (fun i => (-x) • D.second G W i)).symm
  refine (sum_le_sum (g:=fun _ => bondCost d b γ x) fun i _ => ?_).trans_eq ?_
  · have h₂ : (G.ends i.val).card = 2 := by simp [Links.ends,G.proper]
    rw [bondCost,h₂,Nat.cast_ofNat,norm_smul,norm_neg,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (D.second_norm G hg (bundle_norm hv θ i.val)) (abs_nonneg _)) (Real.exp_pos _).le
  simp [nsmul_eq_mul]

end Embed.Layout

end Exciton
