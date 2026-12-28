module

public import Exciton.FiniteJump

/-! Uniqueness up to reversal of an island colouring and automatic orientation of contacts in bipartite microscopic arrays. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}
variable {κ Y : Type} [Fintype κ] (K : κ → Island Y U) {n p m : ℕ} {x w u : ℝ}

def Checked (g : Net Z R) (χ : Z → ℝ) :=
  (∀ z, χ z * χ z = 1) ∧ ∀ r, χ (g.dst r) = -χ (g.src r)

omit [Fintype Z] [DecidableEq Z] [Fintype R] in
theorem on_component {V : Z → ℂ} (h : Linked g) (he : ∀ r, V (g.dst r) = V (g.src r))
    (x y : Z) : V x = V y := by
  obtain ⟨_,hx⟩ := h x y
  induction hx with
  | stay => rfl
  | step hs _ ih =>
    obtain ⟨r,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hs
    · exact (he r).symm.trans ih
    exact (he r).trans ih

namespace Layout
variable (D : Layout T Z U) {χ : Z → ℝ}

omit [Fintype T] [Fintype R] [Fintype Z] [DecidableEq Z] [DecidableEq T] in
theorem flip_color (h : Checked (D.assemble g t) χ) (a : T) :
    ∃ r : ℝ, r*r = 1 ∧ ∀ x, color (D.piece a).left x = r*(χ ((D.piece a).p x):ℂ) := by
  let I := D.piece a
  let V (z : I.X) := color I.left z * (χ (I.p z):ℂ)
  have he (i) : V (I.f.dst i) = V (I.f.src i) := by
    have hh : χ (I.p (I.f.dst i)) = -χ (I.p (I.f.src i)) := h.2 (.inl ⟨a,i⟩)
    dsimp only [V]
    rw [I.two i,hh,Complex.ofReal_neg,neg_mul_neg]
  cases isEmpty_or_nonempty I.X with
  | inl hh =>
    exact ⟨1,one_mul _,fun x => isEmptyElim (α:=I.X) x⟩
  | inr hh =>
    obtain ⟨y⟩ := hh
    let r : ℝ := (if y ∈ I.left then 1 else -1) * χ (I.p y)
    have hy : (r:ℂ) = V y := by by_cases hj : y ∈ I.left <;> simp [r,V,color,hj]
    refine ⟨r,?_,fun x => ?_⟩
    · unfold r
      split <;> simp [h.1]
    rw [hy,on_component I.positive.linked he y x]
    dsimp only [V]
    rw [mul_assoc,← Complex.ofReal_mul,h.1,
      Complex.ofReal_one,mul_one]

omit [Fintype T] [Fintype R] [Fintype Z] [Fintype ι] [DecidableEq Z] [DecidableEq ι] in
theorem match_color (h : Checked (D.assemble g t) χ) (G : Links T ι)
    (α : R → ι) (i : ι) : ∃ u, D.matched G g α i u := by
  obtain ⟨l,hl,he⟩ := D.flip_color h (G.l i)
  obtain ⟨r,hr,hf⟩ := D.flip_color h (G.r i)
  refine ⟨-(l*r),by rw [neg_mul_neg,mul_mul_mul_comm,hl,hr,mul_one],?_⟩
  intro j _ x y hxy
  have h₀ : χ (g.dst j) = -χ (g.src j) := h.2 (.inr j)
  have h₁ : χ (D.p₁ G i x) = -χ (D.p₂ G i y) := by
    rcases hxy with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rw [hx,hy] at h₀
    · exact h₀
    linarith
  rw [he,hf,show χ ((D.piece (G.l i)).p x) = _ from h₁,Complex.ofReal_neg,
    Complex.ofReal_neg,Complex.ofReal_mul]
  have h₂ : (r:ℂ)*r = 1 := by exact_mod_cast hr
  change (l:ℂ) * -(χ (D.p₂ G i y) : ℂ) = -((l:ℂ)*r) * ((r:ℂ)*(χ (D.p₂ G i y):ℂ))
  linear_combination (l:ℂ) * (χ (D.p₂ G i y):ℂ) * h₂

end Layout

end Embed

end Exciton
