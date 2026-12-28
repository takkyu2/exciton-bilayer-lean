module

public import Exciton.SlotSpectator

/-! A face bond acts on one tree of each of two distinct cells. The opposite trees are spectators. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

theorem face_fixed (σ τ : Board s r N) (ho : o ≠ o') (b u : Bool) :
    Desk.ExceptTwo (treePlace s r o b) (treePlace s r o' u) (basis h hu hw N σ) (basis h hu hw N τ) ↔
    Desk.ExceptTwo (.inl o) (.inl o') σ τ ∧
      armCoord (!b) (forestState σ o) = armCoord (!b) (forestState τ o) ∧
      armCoord (!u) (forestState σ o') = armCoord (!u) (forestState τ o') := by
  have hr := read_back h hu hw
    (fun a => a ≠ treePlace s r o b ∧ a ≠ treePlace s r o' u) σ τ
  simp only [and_imp] at hr
  rw [Desk.ExceptTwo,hr]
  constructor
  · rintro ⟨he,hf⟩
    refine ⟨?_, he o (!b) (by simp [treePlace]) (by simp [treePlace,ho]),
      he o' (!u) (by simp [treePlace,ho.symm]) (by simp [treePlace])⟩
    rintro (z|⟨z,i⟩) hx hy
    · exact (both_arms (forestState σ z) (forestState τ z)).mp fun a =>
        he z a (fun e => hx (congrArg Sum.inl (congrArg Prod.snd e)))
          (fun e => hy (congrArg Sum.inl (congrArg Prod.snd e)))
    exact Finset.ext fun l => hf z i l (by simp [lonePlace,treePlace]) (by simp [lonePlace,treePlace])
  rintro ⟨he,hx,hy⟩
  constructor
  · intro z a hp hq
    by_cases hz : z=o
    · subst z
      have ha : a ≠ b := fun h => hp (by rw [h])
      rw [show a=(!b) from by cases a <;> cases b <;> (first | rfl | contradiction)]
      exact hx
    by_cases hz' : z=o'
    · subst z
      have ha : a ≠ u := fun h => hq (by rw [h])
      rw [show a=(!u) from by cases a <;> cases u <;> (first | rfl | contradiction)]
      exact hy
    exact congrArg (armCoord a) (he (.inl z) (by simpa using hz) (by simpa using hz'))
  intro z i l _ _
  exact iff_of_eq (congrArg (fun q : Finset (Bin i) => l ∈ q) (he (.inr (z,i)) (by simp) (by simp)))

end Atlas

end Exciton
