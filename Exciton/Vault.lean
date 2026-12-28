module

public import Exciton.HaloSeries

/-! Minimization over one real mode and stability of the minimizer. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {K : I → I → ℝ}
    {F : ℝ → (I → ℝ) → ℝ} {M D : ℝ} {x y u v : ℝ} {A : I → ℝ} {i j : I}

def zone := Set.Icc (-(1/4):ℝ) (1/4:ℝ)

theorem in_zone : x ∈ zone ↔ |x| ≤ 1/4 := abs_le.symm

structure Basin (F : ℝ → (I → ℝ) → ℝ) (K : I → I → ℝ) (M D : ℝ) : Prop where
  pos : 0 < M
  nonneg : 0 ≤ D
  cont : ∀ A, ContinuousOn (fun x => F x A) zone
  well : ∀ x u : ℝ, |x| ≤ 1/4 → |u| ≤ 1 → ∀ A,
    M/4*u^2 ≤ F (x+u) A + F (x-u) A - 2*F x A
  mixed : ∀ x y : ℝ, |x| ≤ 1/4 → |y| ≤ 1/4 → ∀ A i u,
    |diff (F y) A (Pi.single i u) - diff (F x) A (Pi.single i u)| ≤ D*|u| * |y-x|
  flat : ∀ x : ℝ, |x| ≤ 1/4 → FlatBound (F x) K

namespace Basin
variable (h : Basin F K M D)
include h

theorem minimum (A : I → ℝ) :
    ∃ x : ℝ, |x| ≤ 1/4 ∧ ∀ y : ℝ, |y| ≤ 1/4 → F x A ≤ F y A := by
  obtain ⟨x,hx,hf⟩ := isCompact_Icc.exists_isMinOn
    (show zone.Nonempty from ⟨0,in_zone.mpr (by norm_num)⟩) (h.cont A)
  exact ⟨x,in_zone.mp hx,fun y hy => hf (in_zone.mpr hy)⟩

def site (A : I → ℝ) := Classical.choose (h.minimum A)

def low (A : I → ℝ) := F (h.site A) A

theorem small (A : I → ℝ) : |h.site A| ≤ 1/4 := (Classical.choose_spec (h.minimum A)).1

theorem below (A : I → ℝ) (hx : |x| ≤ 1/4) :
    h.low A ≤ F x A :=
  (Classical.choose_spec (h.minimum A)).2 x hx

theorem gap (A : I → ℝ) (hy : |y| ≤ 1/4) :
    M/16*(y-h.site A)^2 ≤ F y A - h.low A := by
  let x := h.site A
  have hx : |x| ≤ 1/4 := h.small A
  have hv : |(y+x)/2| ≤ 1/4 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le y x]
  have hu : |(y-x)/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_sub y x]
  have hw := h.well _ _ hv hu A
  rw [show (y+x)/2+(y-x)/2 = y by ring,show (y+x)/2-(y-x)/2 = x by ring] at hw
  change M/16*(y-x)^2 ≤ F y A - F x A
  have hb : F x A ≤ F ((y+x)/2) A := h.below A hv
  linarith

end Basin

end Knots

end Exciton
