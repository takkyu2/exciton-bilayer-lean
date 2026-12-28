module

public import Exciton.VortUnfold

/-! Identify the full mass with a compact angle integral, including all winding numbers. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Glaze
variable {C : Type} [Fintype C] {D R Λ : ℝ} {A : ι → ℝ}

variable (d : Ink ι C D R) {B : ℕ} {α : ℝ} {φ : Wind N → ℝ} {p : Wind N}

open MeasureTheory Filter Topology
variable {F : Pinned N ℝ → ℝ}

theorem Ink.section_term (hφ : Continuous φ) (hs : Summable (d.cellTerm A Λ φ p))
    (x : Faces N × Coloring N C) :
    (∑' z : SectionAt x, d.cellTerm A Λ φ p z.val) = d.term A Λ φ p x := by
  by_cases h : legal x.1
  · let u := representative x.1
    let e := threading x h.rep
    let g := fun z => d.cellTerm A Λ φ p (sew u z,x.2)
    have hg : Summable g := hs.comp_injective
      (Subtype.val_injective.comp e.injective)
    rw [← e.tsum_eq (fun z => d.cellTerm A Λ φ p z.val)]
    change (∑' z, g z) = _
    rw [hg.tsum_prod]
    simp only [Ink.term,Ink.record,orbitTest,h,ite_true,orbital,← tsum_mul_left]
    exact tsum_congr fun k => d.unfold_gradient hφ u x.2 k (hg.prod_factor k)
  have : IsEmpty (SectionAt x) := ⟨fun z =>
    h ⟨z.val.1,congrArg Prod.fst (show labelOf z.val = x from z.property)⟩⟩
  simp [Ink.term,Ink.record,orbitTest,h]

theorem Ink.angle_sum (hφ : Continuous φ) (hs : d.edgeSum A Λ φ p F) :
    HasSum (d.term A Λ φ p) (∫ t in cube (Free N), F t) := by
  have ht := d.cells hφ hs
  have he := ht.tsum_fiberwise labelOf
  rwa [show _ = d.term A Λ φ p from funext (d.section_term hφ ht.summable)] at he

theorem Ink.angle_fall {F₀ F₁ F₂ : Pinned N ℝ → ℝ}
    (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (hφ : MildField φ α) (he : α ≤ 1/64)
    (hev : ∀ p, φ (-p) = φ p) (hp : p ∈ zone A univ) (hn : ‖whole A N p‖ ≤ 1/4)
    (hz : d.edgeSum A Λ φ 0 F₀) (hu : d.edgeSum A Λ φ p F₁)
    (hv : d.edgeSum A Λ φ (-p) F₂) :
    (∫ t in cube (Free N), F₁ t) + (∫ t in cube (Free N), F₂ t) ≤
      (2-‖whole A N p‖^2/8) * (∫ t in cube (Free N), F₀ t) := by
  have hj : Continuous φ := by obtain ⟨_,_,hj,_⟩ := hφ; exact jet_cont hj
  have h₀ := d.angle_sum hj hz
  have h₁ := d.angle_sum hj hu
  have h₂ := d.angle_sum hj hv
  rw [← h₀.tsum_eq,← h₁.tsum_eq,← h₂.tsum_eq]
  exact d.fall hd ha hc hb hw hφ he hev hp hn h₀.summable h₁.summable h₂.summable

end Exciton.Boreas.Vortex
