module

public import Exciton.SlotCharge
public import Exciton.PortSpectators

/-! Restriction of a spin configuration to an arbitrary set of spectator sites. -/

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

theorem read_back (P : Place s r N → Prop) (σ τ : Board s r N) :
    (∀ a, P a → basis h hu hw N σ a = basis h hu hw N τ a) ↔
    (∀ o b, P (treePlace s r o b) →
      armCoord b (forestState σ o) = armCoord b (forestState τ o)) ∧
    (∀ o i (l : Bin i), P (lonePlace o l.val) → (l ∈ trayState σ o i ↔ l ∈ trayState τ o i)) := by
  have ht (o : Point N) (b : Bool) :
      basis h hu hw N σ (treePlace s r o b) = basis h hu hw N τ (treePlace s r o b) ↔
      armCoord b (forestState σ o) = armCoord b (forestState τ o) :=
    (leg d s r).injective.eq_iff
  have hs (o : Point N) (i : Rack d s r) (l : Bin i) :
      basis h hu hw N σ (lonePlace o l.val) = basis h hu hw N τ (lonePlace o l.val) ↔
      (l ∈ trayState σ o i ↔ l ∈ trayState τ o i) := by
    change writeBoard h hu hw σ (lonePlace o l.val) = writeBoard h hu hw τ (lonePlace o l.val) ↔ _
    rw [write_atom h hu hw σ o i l,write_atom h hu hw τ o i l,Atom.bitMap.injective.eq_iff]
    simp [Atom.mark]
  constructor
  · exact fun he => ⟨fun o b hp => (ht o b).mp (he _ hp),fun o i l hp => (hs o i l).mp (he _ hp)⟩
  rintro ⟨he,hf⟩ ⟨b|e|l,o⟩ hp
  · exact (ht o b).mpr (he o b hp)
  · exact twin_unique _ _
  exact (hs o _ (digit l)).mpr (hf o _ (digit l) hp)

omit [NeZero r] in
theorem both_arms (p q : Coupled.Pair (Fan.count (Arm d) r)) :
    (∀ b, armCoord b p = armCoord b q) ↔ p=q :=
  ⟨fun he => Prod.ext (he false) (he true),fun he => by subst q; intro; rfl⟩

theorem inner_fixed (σ τ : Board s r N) (o : Point N) :
    Desk.ExceptTwo (treePlace s r o false) (treePlace s r o true)
      (basis h hu hw N σ) (basis h hu hw N τ) ↔ Desk.Except (.inl o) σ τ := by
  have hr := read_back h hu hw
    (fun a => a ≠ treePlace s r o false ∧ a ≠ treePlace s r o true) σ τ
  simp only [and_imp] at hr
  rw [Desk.ExceptTwo,hr]
  constructor
  · rintro ⟨he,hf⟩ (p|⟨p,i⟩) hp
    · exact (both_arms (forestState σ p) (forestState τ p)).mp fun b =>
        he p b (fun e => hp (congrArg Sum.inl (congrArg Prod.snd e)))
          (fun e => hp (congrArg Sum.inl (congrArg Prod.snd e)))
    exact Finset.ext fun l => hf p i l (by simp [lonePlace,treePlace]) (by simp [lonePlace,treePlace])
  intro he
  constructor
  · intro p b hv hw
    have hp : p ≠ o := by
      rintro rfl
      cases b <;> contradiction
    exact congrArg (armCoord b) (he (.inl p) (by simpa using hp))
  intro p i l _ _
  exact iff_of_eq (congrArg (fun q : Finset (Bin i) => l ∈ q) (he (.inr (p,i)) (by simp)))

end Atlas

end Exciton
