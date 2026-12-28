module

public import Exciton.SpinNetwork

/-! A single exchange term as a function of the two labels. A saturated island contributes only a scalar. -/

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

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}

omit [Fintype Z] [DecidableEq Z] in
theorem paired_scalar (a c : T) (z : ℂ) : D.paired a c (z • 1) = z • 1 := by
  ext u v
  rw [paired,Matrix.of_apply,sum_eq_single (v a,v c)]
  · have he : D.putTwo v a c (v a,v c) = v := by simp [putTwo,put]
    simp [he,Matrix.one_apply,eq_comm]
  · intro i _ hi
    simp [hi]
  simp

def effect (g : Net Z R) (α : R → ι) (i : ι) (a c : T) (δ ϕ : ℝ) :=
  D.paired a c (phasedLaw (D.piece a).positive (D.piece c).positive (D.piece a).left
    (D.piece c).left (entries (D.piece a).p (D.piece c).p g α i) δ (phase ϕ))

def largeAt (a : T) := (D.piece a).leftᶜ.card < (D.piece a).left.card

def closedCost (g : Net Z R) (α : R → ι) (i : ι) (a c : T) :=
  closedShift (D.piece a).positive (D.piece c).positive (D.piece a).left
    (D.piece c).left (entries (D.piece a).p (D.piece c).p g α i)

omit [Fintype ι] in
omit [Fintype Z] in
theorem effect_closed (hs : ¬(D.largeAt a ∧ D.largeAt c)) (g : Net Z R) (α : R → ι)
    (i : ι) (δ ϕ : ℝ) : D.effect g α i a c δ ϕ = D.closedCost g α i a c • 1 := by
  unfold largeAt at hs
  unfold effect phasedLaw law forwardLaw
  simp only [dite_eq_right hs,smul_zero,conjTranspose_zero,add_zero]
  exact D.paired_scalar _ _ _

omit [Fintype Z] in
theorem network_as (G : Links T ι) (g : Net Z R) (α : R → ι) (δ ϕ : ι → ℝ) :
    D.network G g α δ ϕ = ∑ i, D.effect g α i (G.l i) (G.r i) (δ i) (ϕ i) := rfl

def colorAt (g : Net Z R) (α : R → ι) (i : ι) (a c : T) (σ : ℝ) :=
  Aligned (D.piece a).left (D.piece c).left
    (entries (D.piece a).p (D.piece c).p g α i) σ

omit [Fintype T] [Fintype ι] [Fintype Z] in
theorem color_fixed (h : D.Phases G g α θ δ ϕ) (hl : G.l i = a) (hr : G.r i = c)
    (ha : D.colorAt g α i a c 1)
    (ht : entries (D.piece a).p (D.piece c).p g α i ≠ 0) : δ i = 1 := by
  have hb : D.colorAt g α i (G.l i) (G.r i) (δ i) := (h.color i).aligned
  rw [hl,hr] at hb
  by_contra he
  apply ht
  ext x y
  rw [Matrix.zero_apply]
  by_contra hy
  have hc := (hb.color_eq x y hy).symm.trans (ha.color_eq x y hy)
  exact he (Complex.ofReal_injective (mul_right_cancel₀ (by unfold Magnet.color; split <;> simp) hc))

end Layout

end Embed

end Exciton
