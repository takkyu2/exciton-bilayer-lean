module

public import Exciton.VortMove

/-! An anchored test depending only on the integer curl, the mark and the external field. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology
variable {A : ι → ℝ} {Λ α : ℝ} {φ : Wind N → ℝ} {p w : Wind N} {l₀ : List (Wind N)}


variable {v : Raw N} {q : Faces N}

open Classical in
def representative (q : Faces N) : Lines N := if h : legal q then h.choose else 0

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem legal.rep (h : legal q) : curl (representative q) = q := by
  simpa [representative,h] using h.choose_spec

def orbital (A : ι → ℝ) (Λ : ℝ) (f : Wind N → ℝ) (w p : Wind N) :=
  ∑' k, anchored A Λ f (w+winding A N Λ k+p)

open Classical in
def orbitTest (A : ι → ℝ) (Λ : ℝ) (f : Wind N → ℝ) (p : Wind N) (v : Raw N) :=
  if legal v.1 then orbital A Λ f (lift A Λ (castLines (representative v.1)) v.2) p else 0

theorem orbit_restricted (A : ι → ℝ) (Λ : ℝ) (f : Wind N → ℝ) (p : Wind N) :
    restricted (orbitTest A Λ f p) := fun v hv => by simp [orbitTest,hv]

theorem lifts.orbit (h : lifts A Λ v w) (f : Wind N → ℝ) (p : Wind N) :
    orbitTest A Λ f p v = orbital A Λ f w p := by
  have hl : legal v.1 := by
    obtain ⟨_,⟨u,_,hu,_⟩,_⟩ := h
    exact ⟨_,hu⟩
  obtain ⟨k,t,ht⟩ := h.move hl.rep
  simp only [orbitTest,hl,ite_true,orbital,ht]
  rw [← (Equiv.addLeft k).tsum_eq (fun j =>
    anchored A Λ f (lift A Λ (castLines (representative v.1)) v.2+winding A N Λ j+p))]
  refine tsum_congr fun j => ?_
  rw [show Equiv.addLeft k j = k+j from rfl,winding_add]
  rw [← anchored_translate A Λ f _ t]
  congr 1
  abel

theorem anchored_nn {f : Wind N → ℝ} (h : ∀ p, 0 ≤ f p) (p : Wind N) :
    0 ≤ anchored A Λ f p := integral_nonneg fun _ => h _

end Exciton.Boreas.Vortex
