module

public import Exciton.HarborInk

/-! Identify the charge phasor on a pinned cube and sum a positive shift of its real part. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

variable {z₁ z₂ : Wind N} {U₀ V₀ : Wind N → ℂ} {F₁ F₂ : ℕ → Finset (Point N)}
    {Z₁ : Set (Point N × ℕ)} {S : Finset (Point N)} {l₁ : List (Wind N)}
    {I : Type} [Fintype I] {Q : I → Wind N} {k₀ : I → ℝ}
    {G₁ : Wind N → Wind N} {H₁ : Wind N → Wind N →ₗ[ℝ] Wind N}

variable {u v : Point N → ℝ} {Q₀ : ι → Arc}
    {g₀ : (Edge N → ℝ) → ℝ} {U₁ V₁ : (Edge N → ℝ) → ℂ}
    {r₁ r₂ : Edge N → ℝ}

open Torus.Trails
variable {Q₁ : ι → Arc} {b₀ : Edges N} {z₀ : Lines N} {b₁ : Point N → ι → ℝ}
    {v₀ : Raw N} {k₁ : ι → ℤ}

variable {G : ℂ → (Point N → ℝ) → ℝ} {H : (Edge N → ℝ) → ℝ}
    {χ : (Point N → ℝ) → ℂ} {ξ η : ℝ} {K₀ : Edge N → Edge N → ℝ} {Z : Wind N → ℂ}
    {d₀ : ℝ} {b : Knots.Basin (spread G) K₀ (sizeR N) d₀}

variable {K : ι → ℝ} {M : List (Packet N)} {φ₀ : Wind N → ℝ}
    {Φ : ℝ → Wind N → ℝ} {C₀ : ℝ → ℝ}

def pairMode (x y : Point N) (χ : (Point N → ℝ) → ℂ) (u : Point N → ℝ) :=
  (Complex.exp (↑(u x-u y)*Complex.I)*χ u).re

theorem electrode_pinned (ha : Coeff A) (hΛ : 0 < Λ) (x y : Point N)
    (z : Lines N) (b : Point N → ι → ℝ) (t : Pinned N ℝ) :
    phasor (electrode A Λ x y) (lift A Λ (castLines z) b+0+pinnedMap N A Λ t) =
      Complex.exp (↑(unitAngle t x-unitAngle t y)*Complex.I) := by
  obtain ⟨k,hk⟩ := pairSignal_turn ha x y z b Λ
  rw [add_zero,phasor_add,turn_one hΛ hk,one_mul,phasor,volts,electrode,
    LinearMap.smul_apply,smul_eq_mul,pinnedMap_grad,pairSignal_grad ha,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,unitAngle,unitAngle]
  congr 3
  field_simp

namespace Carried
variable (h : Carried Q₁ χ Z) (ht : Tuning Q₁ A D R Λ) (ha : Coeff A) (hΛ : 0 < Λ)
include h ht ha hΛ

theorem real_pinned (x y : Point N) (z : Lines N) (b : Point N → ι → ℝ) (t : Pinned N ℝ) :
    phaseRead A Λ x y Z (lift A Λ (castLines z) b+0+pinnedMap N A Λ t) =
      pairMode x y χ (unitAngle t) := by
  rw [phaseRead,charged,pairMode,electrode_pinned ha hΛ,h.value _ _ (ht.pinned z b t)]

theorem real_cont (x y : Point N) :
    Continuous (fun t => pairMode x y χ (unitAngle t)) := by
  refine ((h.small A Λ x y).cont.comp (pinnedMap N A Λ).continuous_of_finiteDimensional).congr
    (fun t => ?_)
  have he := h.real_pinned ht ha hΛ x y 0 0 t
  rwa [show castLines (0 : Lines N) = 0 by funext i x; simp [castLines],
    lift_zero,add_zero,zero_add] at he

theorem edge {C : Type} [Fintype C] (d : Ink ι C D R) {H₀ : Pinned N ℝ → ℝ}
    (hs : d.edgeSum A Λ φ 0 H₀) (x y : Point N) :
    d.edgeSum A Λ (funded φ (phaseRead A Λ x y Z)) 0
      (fun t => (8+pairMode x y χ (unitAngle t))*H₀ t) := by
  refine ⟨(continuous_const.add (h.real_cont ht ha hΛ x y)).mul hs.1,fun t => ?_⟩
  refine ((hs.2 t).mul_left (8+pairMode x y χ (unitAngle t))).congr_fun fun u => ?_
  rw [Ink.edgeTest,Ink.edgeTest,(h.small A Λ x y).shell_eq]
  rw [h.real_pinned ht ha hΛ,mul_left_comm]

end Carried

end Exciton.Boreas.Vortex
