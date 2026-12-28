module

public import Exciton.VortFlux

/-! Disjoint spatial energy accounts for separated ancestors, growing by one annulus. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {b : ι → Point N → ℝ} {q : Faces N}

def collar (X : Finset (Point N)) (r : ℕ) := X.biUnion fun x => ball x (r-1)

def apart (X Y : Finset (Point N)) (d : ℕ) :=
  ∀ x ∈ X, ∀ y ∈ Y, d < distance x y

def meet (X Y : Finset (Point N)) (d : ℕ) :=
  ∃ x ∈ X, ∃ y ∈ Y, distance x y ≤ d

theorem collar_iff : x ∈ collar X r ↔ ∃ y ∈ X, distance y x ≤ r-1 := by
  simp only [collar,mem_biUnion,mem_ball]

theorem collar_sub (X : Finset (Point N)) (r : ℕ) : X ⊆ collar X r :=
  fun x hx => collar_iff.mpr ⟨x,hx,by simp⟩

theorem collar_mono (X : Finset (Point N)) (h : r ≤ s) : collar X r ⊆ collar X s := by
  intro x hx
  obtain ⟨y,hy,hh⟩ := collar_iff.mp hx
  exact collar_iff.mpr ⟨y,hy,by omega⟩

theorem collar_union (X Y : Finset (Point N)) (r : ℕ) :
    collar (X ∪ Y) r = collar X r ∪ collar Y r := by
  ext x
  simp only [collar_iff,mem_union]
  grind

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem apart.mono {d e : ℕ} (h : apart X Y d) (he : e ≤ d) : apart X Y e :=
  fun _ hx _ hy => lt_of_le_of_lt he (h _ hx _ hy)

theorem apart.symm {d : ℕ} (h : apart X Y d) : apart Y X d :=
  fun x hx y hy => (rev x y).symm ▸ h y hy x hx

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem apart.disjoint {d : ℕ} (h : apart X Y d) : Disjoint X Y :=
  disjoint_left.mpr fun x hx hy => by simpa using h x hx x hy

theorem apart.collars {d : ℕ} (h : apart X Y d) (hd : 2*(r-1) ≤ d) :
    Disjoint (collar X r) (collar Y r) := by
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨x,hx,h₁⟩ := collar_iff.mp hz
  obtain ⟨y,hy,h₂⟩ := collar_iff.mp hz'
  have he := tri x z y
  rw [rev z y] at he
  have := h x hx y hy
  omega

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem realizes.mono (h : realizes b q X) (hs : Y ⊆ X) : realizes b q Y :=
  fun x hx => h x (hs hx)

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem onSites.mono (h : onSites q X) (hs : X ⊆ Y) : onSites q Y :=
  fun x hx => h x (fun he => hx (hs he))

theorem ring_gain (hr : 0 < r) (ho : o ∈ X) (hd : X ⊆ ball o r)
    (he : realizes b q (collar X (16*r))) (hs : onSites q X) (hn : ¬ neutral q) :
    484 * cost b (collar X r) + 1 ≤ 484 * cost b (collar X (16*r)) := by
  have hb : ball o (5*r) ⊆ collar X (16*r) := by
    intro x hx
    have := mem_ball.mp hx
    exact collar_iff.mpr ⟨o,ho,by omega⟩
  obtain ⟨z,i,j,hg⟩ := ring_energy hr (he.mono hb) (hs.mono hd) hn
  have ha : Disjoint (collar X r) (ringSet o z i j r) := by
    refine disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨x,hx,hh⟩ := collar_iff.mp hy
    have := mem_ball.mp (hd hx)
    have := (ring_iff.mp hy').2
    have := tri o x y
    omega
  have hl := cost_mono b (union_subset (collar_mono X (by omega : r ≤ 16*r))
    (show ringSet o z i j r ⊆ collar X (16*r) from
      fun _ hx => hb (mem_ball.mpr (ring_iff.mp hx).1.1)))
  rw [cost,sum_union ha] at hl
  unfold cost at *
  linarith only [hl,hg]

theorem join_cost (b : ι → Point N → ℝ) (h : Disjoint (collar X r) (collar Y r)) :
    cost b (collar (X ∪ Y) r) = cost b (collar X r) + cost b (collar Y r) := by
  rw [collar_union,cost,sum_union h]; rfl

end Exciton.Boreas.Vortex
