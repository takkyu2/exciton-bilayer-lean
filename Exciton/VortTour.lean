module

public import Exciton.VortCollar

/-! A tour of the surviving support. Joining two tours costs twice the contact distance. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


def laps (X : Finset (Point N)) (l : ℕ) (f : Point N → ℕ) :=
  (∀ x ∈ X, f x ≤ l) ∧ ∀ x ∈ X, ∀ y ∈ X, f x ≤ f y →
    f x + distance x y ≤ f y ∧ f y + distance x y ≤ f x + l

def tour (X : Finset (Point N)) (l : ℕ) := ∃ f, laps X l f

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem tour.one (x : Point N) : tour {x} 0 := by
  refine ⟨fun _ => 0,?_⟩
  simp [laps]

variable {f g : Point N → ℕ}

theorem laps.rotate (h : laps X l f) (ho : o ∈ X) :
    ∃ g, laps X l g ∧ g o = 0 := by
  let u x := if f o ≤ f x then f x - f o else f x + l - f o
  refine ⟨u,⟨fun x hx => ?_,?_⟩,by simp [u]⟩
  · have := h.1 x hx
    unfold u
    split <;> omega
  intro x hx y hy
  have h₁ := h.1 x hx
  have h₂ := h.1 y hy
  have h₃ := h.1 o ho
  have h₄ := h.2 x hx y hy
  have h₅ := h.2 y hy x hx
  rw [rev y x] at h₅
  simp only [u]
  split_ifs <;> omega

theorem tour.diam (h : tour X l) (hx : x ∈ X) (hy : y ∈ X) :
    distance x y ≤ l := by
  obtain ⟨f,hf,h₁⟩ := h.choose_spec.rotate hx
  have h₂ := hf.2 x hx y hy (by omega)
  have := hf.1 y hy
  omega

theorem laps.to_root (h : laps X l f) (hx : x ∈ X) (ho : o ∈ X) (he : f o = 0) :
    distance x o ≤ f x ∧ f x + distance x o ≤ l := by
  have hh := h.2 o ho x hx (by omega)
  rw [rev o x] at hh
  omega

theorem tour.join (h : tour X l) (h' : tour Y m) (hd : Disjoint X Y)
    (hm : meet X Y r) : tour (X ∪ Y) (l + m + 2*r) := by
  obtain ⟨u,hu,v,hv,huv⟩ := hm
  obtain ⟨f,hf,h₁⟩ := h.choose_spec.rotate hu
  obtain ⟨g,hg,h₂⟩ := h'.choose_spec.rotate hv
  let a x := if x ∈ X then f x else l+r+g x
  have left (x) (hx : x ∈ X) : a x = f x := ite_eq_left hx
  have right (x) (hx : x ∈ Y) : a x = l+r+g x :=
    ite_eq_right (fun h => disjoint_left.mp hd h hx)
  have across (x) (hx : x ∈ X) (y) (hy : y ∈ Y) :
      a x + distance x y ≤ a y ∧ a y + distance x y ≤ a x + (l+m+2*r) := by
    have h₃ := hf.to_root hx hu h₁
    have h₄ := hg.to_root hy hv h₂
    have h₅ := tri x u y
    have h₆ := tri u v y
    rw [rev v y] at h₆
    rw [left x hx,right y hy]
    omega
  refine ⟨a,⟨?_,?_⟩⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · rw [left _ hx]; have := hf.1 _ hx; omega
    rw [right _ hx]; have := hg.1 _ hx; omega
  intro x hx y hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · rw [left _ hx,left _ hy]
    have := hf.2 _ hx _ hy
    omega
  · exact fun _ => across _ hx _ hy
  · have he := across _ hy _ hx
    rw [rev y x] at he
    omega
  rw [right _ hx,right _ hy]
  have := hg.2 _ hx _ hy
  omega

end Exciton.Boreas.Vortex
