module

public import Exciton.ReefWound
public import Exciton.CovePhase
public import Exciton.GaleAngle

/-! All integer representatives and all winding sectors lead to wound angular fields. -/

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

omit [∀ i, NeZero (N i)] in
theorem Tuning.wound (h : Tuning Q₁ A D R Λ) (z : Lines N) (u : Point N → ℝ)
    (b : Point N → ι → ℝ) :
    Wound (radianMap N Q₁ (lift A Λ (castLines z + delta u) b)) (fun x => 2*π*u x) := by
  refine ⟨fun e => z e.2 e.1,?_⟩
  funext e
  change -(physical _ e.1 e.2 / _) = _
  rw [physical_lift,← h.step]
  simp only [Solis.period,Pi.add_apply,castLines,delta,diff,Trails.slope,tip]
  have he := (Q₁ e.2).positive
  field_simp
  ring

omit [∀ i, NeZero (N i)] in
theorem Tuning.pinned (h : Tuning Q₁ A D R Λ) (z : Lines N)
    (b : Point N → ι → ℝ) (t : Pinned N ℝ) :
    Wound (radianMap N Q₁ (lift A Λ (castLines z) b+0+pinnedMap N A Λ t)) (unitAngle t) := by
  rw [add_zero,pinnedMap_apply,← lift_add,add_zero]
  exact h.wound z (extend t) b

omit [∀ i, NeZero (N i)] in
theorem Tuning.lifted (h : Tuning Q₁ A D R Λ) (hp : lifts A Λ v₀ p)
    (t : Pinned N ℝ) : ∃ u, Wound (radianMap N Q₁ (p+pinnedMap N A Λ t)) u := by
  obtain ⟨b,⟨z,u,_,rfl⟩,rfl⟩ := hp
  rw [pinnedMap_apply,← lift_add,add_zero,add_assoc,← delta_add]
  exact ⟨_,h.wound z _ _⟩

theorem Tuning.wrap (h : Tuning Q₁ A D R Λ) (z : Lines N)
    (b : Point N → ι → ℝ) (k : ι → ℤ) (t : Pinned N ℝ) :
    ∃ u, Wound (radianMap N Q₁
      (lift A Λ (castLines z) b+winding A N Λ k+0+pinnedMap N A Λ t)) u := by
  obtain ⟨f,hf⟩ := stripe_level N k
  rw [add_zero,← lift_level,← lift_add,add_zero]
  refine h.lifted (v₀:=(curl (z+stripe N k), b)) ⟨_,⟨z+stripe N k,-f,rfl,?_⟩,rfl⟩ t
  rw [cast_add,hf]
  funext i x
  simp only [Pi.add_apply,delta,diff,Pi.neg_apply]
  ring

end Exciton.Boreas.Vortex
