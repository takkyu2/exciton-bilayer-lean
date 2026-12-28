module

public import Exciton.FlintEvent

/-! Distribute the phase of a directed event between its two endpoints on an arbitrary local chart. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan Torus Magnet Cold Embed Spread Fermi Virtual Coupled Desk
open Layout Thermal Ribbon Expansion Partitioned Clockwork Filter Topology
open scoped Kronecker ComplexConjugate ComplexOrder
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {N : Axis d → ℕ} [∀ i, NeZero (N i)]
    {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}

open Reservoir
namespace Rime

open Flint Helix
variable (a : Point N → ℝ) {o : Point N} {i : BlockId s r N} {j : Rack d s r}
    {κ t F : ℝ} {x y z : ℂ} {O : Finset (Point N)} {θ : BlockId s r N → ℂ}
    {l : List (Event N)} {n : ℕ} {S : Finset (Beats (Event N) n)}

variable {B Q : Finset (Point N)} {ρ : Axis d → ℝ} {e : Event N} {P : Axis d → ℕ}

def chart (P : Axis d → ℕ) (ρ : Axis d → ℝ) (a : Point N → ℝ) (B : Finset (Point N)) :=
  ∀ x i, x ∈ B ∨ tip (x,i) ∈ B → a (tip (x,i)) - a x = P i*ρ i

variable {a}

omit [∀ i, NeZero (N i)] in
theorem chart.restrict (h : chart P ρ a B) (hQ : Q ⊆ B) : chart P ρ a Q :=
  fun x i hx => h x i (hx.imp (fun he => hQ he) (fun he => hQ he))

omit [∀ (i : Axis d), NeZero (N i)] in
theorem chart.oriented [∀ i, NeZero (P i)] (h : chart P ρ a B) (hN : ∀ i, 3 ≤ N i)
    {x y : Point N} (hx : x ∈ B) (hy : cellStep x y) :
    Tile.orientedPhase P ρ y x = a x - a y := by
  rcases hy with rfl|⟨hy,_⟩
  · simp [Tile.orientedPhase]
  rcases mem_union.mp hy with he|he <;> obtain ⟨i,_,rfl⟩ := mem_image.mp he
  · rw [Tile.at_tip hN,h x i (.inl hx) |>.symm,neg_sub]
  have hh : tip (x - Torus.unit N i,i) = x := by simp [Torus.tip]
  have hc := h (x - Torus.unit N i) i (Or.inr (hh.symm ▸ hx))
  rw [hh] at hc
  rw [show Tile.orientedPhase P ρ (x-Torus.unit N i) x =
      -Tile.orientedPhase P ρ x (x-Torus.unit N i) from (neg_sub ..).symm]
  have ht := Tile.at_tip (P:=P) hN ρ (x-Torus.unit N i) i
  rw [hh] at ht
  rw [ht,neg_neg,hc]

theorem tone_identity (v x y : ℝ) (l r : Bool) (k : Note) :
    tone v (Virtual.phase (x-y)) k =
      tone v (Virtual.phase 0) k *
        (Tide.gain ((2*x:ℝ):ℂ) (some (firstLetter l k)) *
          Tide.gain ((2*y:ℝ):ℂ) (some (lastLetter r k))) := by
  rcases k with _|(_|_) <;>
    simp [tone,firstLetter,lastLetter,Tide.gain,Letter.charge,Coupled.shift,Coupled.phase,
      Virtual.phase,← Complex.exp_neg,sq,← Complex.exp_add] <;> ring_nf <;> simp

theorem endpoints (hN : ∀ i, 3 ≤ N i) (a : Point N → ℝ) (e : Event N) :
    ∏ o, phaseAtCell a e o =
      Tide.gain ((2*a (origin e):ℝ):ℂ) (some (firstLetter e.2.1.val.2.1 e.2.2)) *
      Tide.gain ((2*a (arrival e):ℝ):ℂ) (some (lastLetter e.2.1.val.2.2 e.2.2)) := by
  have hh := no_return hN e
  rw [← mul_prod_erase _ _ (mem_univ (origin e)),prod_eq_single (arrival e)]
  · simp [phaseAtCell,hear,hh]
  · intro o ho hn
    simp [phaseAtCell,hear,hn,(mem_erase.mp ho).1,Tide.gain]
  simp [hh]

end Rime

end Atlas
end Exciton
