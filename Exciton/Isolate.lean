module

public import Exciton.PadWell

/-! Embed the actual on-site interaction and every kinetic bond into the physical two-layer lattice. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

def bondOp (x y : Z) := liftField (singleHop x y)
def siteOp (x : Z) := repulsion (singleHop x x)

def path (p : X → Z) (g : Net X E) (A : E → ℝ) :=
  ∑ i, weight (g.amp i) (A i) • bondOp (p (g.dst i)) (p (g.src i))

def localEnergy (p : X → Z) (g : Net X E) (U : ℝ) :=
  U • (∑ x, siteOp (p x)) - (path p g 0 + (path p g 0)ᴴ)

def isolated (p : X → Z) (g : Net X E) (U : ℝ) :=
  localEnergy p g U - bottom (atHalf_hermitian g U) • 1

theorem isolate_id (hg : Proper g) (U : ℝ) :
    isolated id g U = Magnet.shifted (atHalf_hermitian g U) := by
  rw [isolated,Magnet.shifted,localEnergy]
  have he : centeredFlow g U 0 = atHalf g U := by simp [centeredFlow,atHalf]
  exact congrArg (fun K => K - bottom (atHalf_hermitian g U) • (1:Mat (Fock X)))
    ((centeredFlow_eq hg U 0).symm.trans he)

namespace Place
variable (h : Place e M)
include h

theorem lift (x x' : X) :
    Through (doubleMap M) (pad Y (bondOp x x'))
      (bondOp (e (.inl x)) (e (.inl x'))) := by
  rw [bondOp,pad,← lace_left,bondOp,liftField,liftField]
  exact (channel_push (h.left x x') .one).add (channel_push .one (h.left x x'))

theorem interaction (x : X) :
    Through (doubleMap M) (pad Y (siteOp x)) (siteOp (e (.inl x))) := by
  rw [siteOp,repulsion,pad_sub,pad_real,siteOp,repulsion]
  refine ((h.lift x x).real _).sub ?_
  have ht := channel_push (h.left x x) (h.left x x)
  rw [lace_channel,channel_one] at ht
  exact ht

theorem flow (g : Net X E) (A : E → ℝ) :
    Through (doubleMap M) (pad Y (path id g A)) (path (e ∘ Sum.inl) g A) := by
  simp only [path,pad_sum,pad_smul]
  exact Through.sum _ fun i _ => (h.lift _ _).smul _

theorem isolate (g : Net X E) (U : ℝ) :
    Through (doubleMap M) (pad Y (isolated id g U)) (isolated (e ∘ Sum.inl) g U) := by
  simp only [isolated,localEnergy,pad_sub,pad_real,pad_one,pad_sum,pad_add,← pad_adj]
  exact (((Through.sum _ fun x _ => h.interaction x).real U).sub
    ((h.flow g 0).add (h.adj (h.flow g 0)))).sub (Through.one.real _)

end Place


end Embed

end Exciton
