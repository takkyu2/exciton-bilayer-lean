module

public import Exciton.PassageBridge

/-! Split the unmarked exchange into the interior, the intact exterior and the actual crossing contacts. -/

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

variable {k : ℕ} {i : ι}

def rim (G : Links T ι) (s : Finset T) := incident G s \ within G s

omit [Fintype T] in
theorem on_rim : i ∈ rim G s ↔ (G.l i ∈ s ∧ G.r i ∉ s) ∨ (G.r i ∈ s ∧ G.l i ∉ s) := by
  simp only [rim,mem_sdiff,in_incident,within,mem_filter,mem_univ,true_and,Links.ends,
    mem_insert,mem_singleton,insert_subset_iff,singleton_subset_iff]
  grind

theorem far_set (G : Links T ι) (s : Finset T) :
    (incident G s)ᶜ = within G sᶜ := by
  ext i
  simp only [mem_compl,in_incident,within,mem_filter,mem_univ,true_and,Finset.subset_iff]
  grind

theorem gain_regions (hs : footprint G F ⊆ s) (V : ι → Mat (Fock Z)) (x : ℝ) :
    D.gain G V x Fᶜ = D.gain G V x (within G s \ F) +
      D.gain G V x (within G sᶜ) + D.gain G V x (rim G s) := by
  have hf : F ⊆ within G s := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun _ h => hs (mem_biUnion.mpr ⟨i,hi,h⟩)⟩
  have hg := within_incident G s
  have he : Fᶜ = ((within G s \ F) ∪ rim G s) ∪ (incident G s)ᶜ := by
    ext i
    have h₁ : i ∈ F → i ∈ within G s := fun h => hf h
    have h₂ : i ∈ within G s → i ∈ incident G s := fun h => hg h
    simp only [mem_compl,mem_union,mem_sdiff,rim]
    tauto
  have hd : Disjoint (within G s \ F) (rim G s) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_sdiff.mp hi).1
  have hh : Disjoint ((within G s \ F) ∪ rim G s) (incident G s)ᶜ := by
    refine disjoint_left.mpr fun _ h h' => mem_compl.mp h' ?_
    rcases mem_union.mp h with h|h
    · exact hg (mem_sdiff.mp h).1
    exact (mem_sdiff.mp h).1
  rw [he,gain,sum_union hh,sum_union hd,smul_add,smul_add,far_set,add_right_comm]
  rfl

def edgePrice (d k : ℕ) (b γ x : ℝ) :=
  ((k:ℝ)+1)^4 * (|x| * (b^2/γ) * Real.exp (2*d))

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem spin_cap {a : T} (h : Fintype.card (D.piece a).X ≤ k) :
    Fintype.card (D.Spin a) ≤ k+1 := by
  unfold Spin
  rw [band_card]
  have := (card_le_univ (D.piece a).left).trans h
  omega

theorem crossing_one (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hg : D.uniform γ) (hv : Bound α g b) (hk : ∀ a, Fintype.card (D.piece a).X ≤ k)
    (hi : i ∈ rim G s) (x : ℝ) (d : ℕ) :
    D.CrossingSum s d ((-x) • D.second G (bundle α g θ) i) (edgePrice d k b γ x) := by
  let I := D.Spin (G.l i) × D.Spin (G.r i)
  let A := D.spinMatrix G g α i (δ i) (ϕ i)
  let c := |x| * (b^2/γ) * Real.exp (2*d)
  have hn : ‖D.joinOp (G.l i) (G.r i) A‖ ≤ b^2/γ := by
    rw [show A = D.spinMatrix G g α i (δ i) (ϕ i) from rfl,
      ← D.site_form hr (hθ.color i) (hθ.phase i)]
    exact D.second_norm G hg (bundle_norm hv θ i)
  rw [D.site_form hr (hθ.color i) (hθ.phase i),joinOp,Finset.smul_sum]
  refine CrossingSum.mono (c:=∑ _ : I, ∑ _ : I, c) (CrossingSum.sum _ ?_) ?_
  · intro l _
    rw [Finset.smul_sum]
    refine CrossingSum.sum _ fun j _ => ?_
    rw [← Complex.coe_smul,smul_smul]
    apply D.unit_border (on_rim.mp hi)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((D.join_entry (G.proper i) A l j).trans hn) (abs_nonneg _)) (Real.exp_pos _).le
  have hc : 0 ≤ c := by have := hg.1; unfold c; positivity
  have hI : (Fintype.card I:ℝ) ≤ ((k:ℝ)+1)^2 := by
    unfold I
    rw [Fintype.card_prod,pow_two,Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast D.spin_cap (hk (G.l i)))
      (by exact_mod_cast D.spin_cap (hk (G.r i))) (by positivity) (by positivity)
  simp only [sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hI hI (by positivity) (by positivity)) hc).trans_eq ?_
  unfold edgePrice c
  ring

theorem crossing_price (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hg : D.uniform γ) (hv : Bound α g b) (hk : ∀ a, Fintype.card (D.piece a).X ≤ k)
    (s : Finset T) (x : ℝ) (d : ℕ) :
    D.CrossingSum s d (D.gain G (bundle α g θ) x (rim G s))
      ((rim G s).card * edgePrice d k b γ x) := by
  rw [gain,Finset.smul_sum]
  simpa only [sum_const,nsmul_eq_mul] using CrossingSum.sum (rim G s)
    (fun i hi => D.crossing_one hr hθ hg hv hk hi x d)

end Embed.Layout

end Exciton
