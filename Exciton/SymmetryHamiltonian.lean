module

public import Exciton.SymmetrySector

/-! Lift a weighted graph automorphism through both physical layers and the unchanged repulsion. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

variable {N : Mat (Fixed X (m+1))} {P' : Mat (Fixed X (m+2))}

open Virtual
variable {σ₁ : Equiv.Perm X} {σ₂ : Equiv.Perm E}

structure Symmetry (g : Net X E) (σ : Equiv.Perm X) (τ : Equiv.Perm E) : Prop where
  left : ∀ i, g.dst (τ i) = σ (g.dst i)
  right : ∀ i, g.src (τ i) = σ (g.src i)
  weight : ∀ i, g.amp (τ i) = g.amp i

variable {W : Mat (Fixed X m)}

omit [DecidableEq I] [Fintype I] in
theorem channel_bar (A B : Mat I) : Virtual.channel A B = A ⊗ₖ bar B := rfl

theorem Realizes.relay_move (hw : Realizes σ₁ W) (x y : X) :
    Through (channel W W) (relay m (σ₁ x) (σ₁ y)) (relay m x y) := by
  have ht := (channel_push (hw.reads x y) (Through.one (V:=W))).add
    (channel_push (Through.one (V:=W)) (hw.reads x y))
  simpa only [channel_bar,bar_one,bar_O,relay] using ht

theorem Realizes.toll_move (hw : Realizes σ₁ W) (x : X) :
    Through (channel W W) (toll m (σ₁ x)) (toll m x) := by
  have ht := channel_push (hw.reads x x) (Through.one.sub (hw.reads x x))
  simpa only [channel_bar,bar_sub,bar_one,bar_O,toll] using ht

theorem Realizes.hamiltonian (hw : Realizes σ₁ W) (hg : Proper g)
    (hs : Symmetry g σ₁ σ₂) (U : ℝ) :
    Through (channel W W) (H g m U 0 0) (H g m U 0 0) := by
  rw [h0 hg]
  refine Through.add (Through.neg ?_) (Through.real ?_ _)
  · let f (i : E) := (g.amp i : ℂ) • (relay m (g.dst i) (g.src i) + relay m (g.src i) (g.dst i))
    change Through (channel W W) (∑ i, f i) (∑ i, f i)
    have he : Through (channel W W) (∑ i, f (σ₂ i)) (∑ i, f i) := by
      refine Through.sum _ fun i _ => ?_
      simp only [f,hs.left,hs.right,hs.weight]
      exact ((hw.relay_move ..).add (hw.relay_move ..)).smul _
    rwa [Equiv.sum_comp σ₂ f] at he
  have ht := Through.sum univ (fun x _ => hw.toll_move x)
  rwa [Equiv.sum_comp σ₁ (toll m)] at ht

end Magnet

end Exciton
