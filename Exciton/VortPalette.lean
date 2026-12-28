module

public import Exciton.VortDraw

/-! From single-site packets to a countable alphabet on an ordered set of sites. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Filter
variable {U : Type} {B : ℕ} {D R : ℝ} {L : List (Packet N)} {f : Raw N → ℝ}
    {I : List (Point N)}


structure Palette (N : ι → ℕ) [∀ i, NeZero (N i)] (U : Type) (D R : ℝ) extends Draw U where
  raw : Point N → U → Raw N
  tags : U → ℕ
  zero : ∀ x, raw x blank = 0
  neg : ∀ x t, raw x (turn t) = -raw x t
  off : ∀ x t y, y ≠ x → (raw x t).1 y = 0 ∧ (raw x t).2 y = 0
  bounded : ∀ x t y i, |(raw x t).2 y i| ≤ R
  heavy : ∀ x t, t ≠ blank → 1 ≤ mag (raw x t).1 + tags t
  price : ∀ x t, t ≠ blank → pay t ≤ 100*(↑(mag (raw x t).1 + tags t : ℕ):ℝ) - D*tags t

variable (d : Palette N U D R)

def Palette.packet (x : Point N) (t : U) := seed x (d.raw x t) (d.tags t) (d.pay t)

theorem Palette.good (B : ℕ) (x : Point N) {t : U} (ht : t ≠ d.blank) :
    Good B 0 D R (d.packet x t) :=
  seed_good B x _ _ _ (d.off x t) (d.bounded x t) (d.heavy x t ht) (d.price x t ht)

def Palette.checks : List (Point N) → (Raw N → ℝ) → Prop
  | [], f => 0 ≤ f 0
  | x::I, f => Palette.checks I f ∧ ∀ t, t ≠ d.blank → Palette.checks I (triSum (d.packet x t) f)

def Palette.score (I : List (Point N)) (f : Raw N → ℝ) (a : Fin I.length → U) :=
  (∏ i, d.weight (a i)) * f (∑ i, d.raw (I.get i) (a i))

def Palette.slice (x : Point N) (t : U) (f : Raw N → ℝ) :=
  fun v => f (v+d.raw x t)

theorem Palette.score_cons (x : Point N) (I : List (Point N)) (f : Raw N → ℝ)
    (t : U) (a : Fin I.length → U) :
    d.score (x::I) f (Fin.cons t a) = d.weight t * d.score I (d.slice x t f) a := by
  rw [Palette.score,Palette.score]
  erw [Fin.prod_univ_succ (n:=I.length),Fin.sum_univ_succ (n:=I.length)]
  simp only [Fin.cons_zero,Fin.cons_succ,Palette.slice]
  rw [mul_assoc,add_comm]
  rfl

theorem Palette.score_zero (x : Point N) :
    d.score I (d.slice x d.blank f) = d.score I f := by
  rw [show d.slice x d.blank f = f by funext v; simp [Palette.slice,d.zero]]

theorem Palette.score_tri (x : Point N) (t : U) (f : Raw N → ℝ) (I : List (Point N))
    (a : Fin I.length → U) :
    d.score I (triSum (d.packet x t) f) a =
      d.score I f a + exp (d.pay t)*(d.score I (d.slice x t f) a +
        d.score I (d.slice x (d.turn t) f) a) := by
  simp only [Palette.score,triSum,Palette.packet,seed,Palette.slice,d.neg,sub_eq_add_neg]
  ring

end Exciton.Boreas.Vortex
