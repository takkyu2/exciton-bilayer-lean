module

public import Exciton.Ratio

/-! Partitioning the weak bonds by level sets of a distance on the cells. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {p : Bool}
    {K : Op (Mode X)} {z : Source} {β U : ℝ} {A B : E → ℝ} {w : ℂ} {l : E → ℂ}

structure Layers (d : Pairing X) (g : Net X E) (Ω : Finset E) (f : X → ℕ) : Prop where
  same : ∀ x, f (d.mate x) = f x
  move : ∀ i ∈ Ω, f (g.dst i) ≤ f (g.src i) + 1 ∧ f (g.src i) ≤ f (g.dst i) + 1

def cutAt (g : Net X E) (f : X → ℕ) (i : E) := min (f (g.src i)) (f (g.dst i))

variable {f : X → ℕ} {k : ℕ}

omit [Fintype X] [DecidableEq X] in
theorem Layers.fence (hf : Layers d g Ω f)
    (he : ∀ i, cutAt g f i = k → l i = 0)
    (i : E) (hi : i ∈ Ω) (hl : l i ≠ 0) :
    f (g.dst i) ≤ k ↔ f (g.src i) ≤ k := by
  have h := mt (he i) hl
  unfold cutAt at h
  have := hf.move i hi
  omega

theorem Layers.separate (hf : Layers d g Ω f) (hx : f x = 0) (hy : k < f y)
    (he : ∀ i, cutAt g f i = k → l i = 0)
    (U β : ℝ) (A B : E → ℝ) (w : ℂ) (z : Source) :
    (exp (β • kernel d g Ω U A B w β z l) * Orbital.insertion d x y).trace = 0 := by
  let v : Mode X → ℂ := fun u => if u.2 = false ∧ f u.1 ≤ k then 1 else 0
  apply separate_zero (v := v)
  · intro a b; simp [v,hf.same]
  · simp [v,hx]
  · simp [v,hy.not_ge]
  · simp [v]
  intro i hi hl b
  simp [v,hf.fence he i hi hl]

theorem Layers.decay (hf : Layers d g Ω f) (hx : f x = 0) (y : X)
    (hs : Small g Ω U) (ha : Within Ω A B w 1) (hb : 2000 ≤ β) (hz : Strip β z) :
    let W := kernel d g Ω U A B w β z 1
    ‖(exp (β • W) * Orbital.insertion d x y).trace‖ ≤
      ‖partition W β‖ * (256 / 4^(f y)) := by
  let H := hs.family ha hb hz d
  refine H.cut (F := fun l => (exp (β • kernel d g Ω U A B w β z l) *
    Orbital.insertion d x y).trace) (a := cutAt g f)
    (H.analytic.observable (L := fun _ => Orbital.insertion d x y)
      (fun _ _ => differentiable_const _) β) ?_
    (fun _ hi _ _ he => hf.separate hx hi he ..)
  intro l hl
  exact (cost_insertion _ d x y).insert (H.bounds l hl).2 (by linarith)

end Exciton.Cold
