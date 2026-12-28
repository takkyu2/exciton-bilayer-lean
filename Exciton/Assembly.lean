module

public import Exciton.Layout

/-! Assemble the physical graph on all lattice sites, without adding auxiliary modes. -/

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

abbrev Points := Σ a, (D.piece a).X
abbrev Strong := Σ a, (D.piece a).E
abbrev Edges (R : Type) := D.Strong ⊕ R

def atSite (x : D.Points) := (D.piece x.1).p x.2

omit [Fintype T] [Fintype Z] [DecidableEq T] [DecidableEq Z] in
theorem bijective : Function.Bijective D.atSite := by
  constructor
  · rintro ⟨a,x⟩ ⟨c,y⟩ he
    have hh : a = c :=
      (D.label_p a x).symm.trans ((congrArg D.label he).trans (D.label_p c y))
    subst c
    rw [show x = y from (D.piece a).injective he]
  intro z
  obtain ⟨x,hx⟩ := (D.range (D.label z) z).mpr rfl
  exact ⟨⟨D.label z,x⟩,hx⟩

omit [DecidableEq T] in
theorem sites : ∑ a, ∑ x, siteOp ((D.piece a).p x) = ∑ z : Z, siteOp z := by
  rw [← Fintype.sum_sigma']
  exact (Equiv.ofBijective D.atSite D.bijective).sum_comp siteOp

def dense : Net Z D.Strong where
  dst i := (D.piece i.1).p ((D.piece i.1).f.dst i.2)
  src i := (D.piece i.1).p ((D.piece i.1).f.src i.2)
  amp i := (D.piece i.1).f.amp i.2

def assemble (g : Net Z R) (t : ℝ) : Net Z (D.Edges R) where
  dst := Sum.elim D.dense.dst g.dst
  src := Sum.elim D.dense.src g.src
  amp := Sum.elim D.dense.amp (fun r => t * g.amp r)

def twist (θ : R → ℝ) : D.Edges R → ℝ := Sum.elim 0 θ

omit [Fintype T] [Fintype Z] [Fintype R] [DecidableEq T] [DecidableEq Z] in
theorem proper (hg : Proper g) (t : ℝ) : Proper (D.assemble g t) := by
  rintro (⟨a,i⟩|r)
  · exact fun he => (D.piece a).positive.proper i ((D.piece a).injective he)
  exact hg r

end Layout


end Embed

end Exciton
