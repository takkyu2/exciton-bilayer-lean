module

public import Exciton.RimePrice

/-! One family of graph inequalities for each unintegrated set of directions. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {l m : List E} {Ω Ω' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}


structure Bounds (Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop) (f : E → ℝ) (d : ℝ) : Prop where
  regular : ∃ g H, Jet f g H d ∧ ∀ W B, Ω W B → ∀ x, Graph W B (H x) 0 d 0

theorem Jet.tight (j : Jet f g H D) (hd : 0 ≤ d)
    (hh : ∀ x, Graph LinearMap.id 0 (H x) 0 d 0) : Jet f g H d :=
  {j with nn := hd, bound := fun x y => Expense.base (hh x) hd y}

theorem Bounds.begin (j : Jet f g H D) (hd : 0 ≤ d)
    (h : ∀ W B, Ω W B → Fits W B (2*d) ∧ ∀ x y, ‖W (H x y)‖ ≤ d * ‖W y‖)
    (ho : Ω LinearMap.id 0) : Bounds Ω f (2*d) := by
  have ht (W B) (hw : Ω W B) (x : E) : Graph W B (H x) 0 (2*d) 0 :=
    Graph.beginning ((h W B hw).2 x) hd (h W B hw).1
  exact ⟨g,H,j.tight (by positivity) (ht _ _ ho),ht⟩

theorem Bounds.le (h : Bounds Ω f d) : 0 ≤ d := by
  obtain ⟨_,_,j,_⟩ := h.regular
  exact j.nn

theorem Bounds.relax (h : Bounds Ω f d) (he : d ≤ u) (ho : ∀ W B, Ω' W B → Ω W B) :
    Bounds Ω' f u := by
  obtain ⟨g,H,j,hg⟩ := h.regular
  exact ⟨g,H,j.enlarge he,fun _ _ hw x => (hg _ _ (ho _ _ hw) x).mono j.nn he⟩

def Routes (Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop)
    (l : List E) (d : ℝ) (W B : E →ₗ[ℝ] E) :=
  Ω W (B+cov l) ∧ Safe W B l d

theorem Bounds.move [FiniteDimensional ℝ E] (h : Bounds Ω f d)
    (hd : d ≤ 1/16) (hl : Frame l) :
    ∃ g H, Jet (sweep l f) g H (4*d) ∧
      ∀ W B, Routes Ω l d W B → ∀ x, Graph W B (H x) 0 d 0 := by
  obtain ⟨g,H,j,h₀⟩ := h.regular
  obtain ⟨_,_,g',H',j',h₁⟩ := hl.resolve j hd
  exact ⟨g',H',j',fun W B hh => h₁ W B d 0 0 hh.2 (h₀ W _ hh.1)⟩

theorem Bounds.sweep [FiniteDimensional ℝ E] (h : Bounds Ω f d)
    (hd : d ≤ 1/16) (hl : Frame l) (ho : Ω' LinearMap.id 0)
    (hr : ∀ W B, Ω' W B → Routes Ω l d W B) :
    Bounds Ω' (Glaze.sweep l f) d := by
  obtain ⟨g,H,j,h₀⟩ := h.move hd hl
  exact ⟨g,H,j.tight h.le (h₀ _ _ (hr _ _ ho)),fun _ _ hh => h₀ _ _ (hr _ _ hh)⟩


end Exciton.Glaze
