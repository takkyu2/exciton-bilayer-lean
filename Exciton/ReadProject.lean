module

public import Exciton.ReadSign
public import Exciton.ReadShape

/-! Positive angular weights and pointwise two-site estimates inside the prescribed canonical sector. -/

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

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}


open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}
open Census
open Filter Topology
variable {a : ℝ}
open Knots
variable {A L : Finset (Point N)} {η : ℝ}
open Reservoir
variable {t₁ C₁ : ℝ}
variable {ω b₀ b₁ δ y : ℝ}
variable {z : ℂ} {K : ℝ}

variable {p : ℕ}

def sectorTest (a F : ℝ) (p : ℕ) (error : ℝ) :=
  0 < sector h hu hw ρ (noneAt N) θ a F p ∧
  ∀ B : Point N → Option Letter, clear B → ∀ o u : Point N,
    (∀ i, i ≠ o → i ≠ u → B i = none) →
    ‖sector h hu hw ρ B θ a F p / sector h hu hw ρ (noneAt N) θ a F p /
      labelValue hu hw B θ a F - 1‖ ≤ error

namespace Fine
variable {hu : 0 < U} {hw : 0 < w}
variable (hC : Fine d s r hu hw a F K ε η)
include hC

include hN in
theorem projected (he : ∀ i, Even (side s r i * N i)) (hr : ∀ i, (θ i).im = 0)
    (hy : centeredFor hu hw d s r a F y)
    (hm : (p:ℝ) = (1+y)*Fintype.card (Sites s r N)/2) (hp : p ≤ Fintype.card (Sites s r N))
    (hδ : 0 < δ) (hd : 6*ε + 576*η ≤ δ) (hs : δ ≤ 1/1000000)
    (hc : 576*(2*(Fintype.card (Cell d s r):ℝ)+1) ≤ δ*Fintype.card (Point N)) :
    sectorTest h hu hw ρ θ a F p (12320*δ) := by
  have ht := hC.base
  have hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1 := by simp [hr]
  obtain ⟨x,_,hx,hg⟩ := (hC.shape h hN ρ θ he hr hδ hd hs).select (fit_cells hc hδ)
  constructor
  · rw [assigned h hu hw ρ (noneAt N) θ ht.region.1 hy hm hp,packet_origin,
      ratio_plain (packet_normal h hu hw ρ (noneAt N) θ ht.time F hθ none_clear)] at hx
    exact sign_bare (sector_real h hu hw hN ρ θ he ht hr p)
      (positive_angle h hu hw hN ρ θ he ht (by norm_num) hr) hx
  intro B hb o u hq
  rw [← sector_ratio h hu hw ρ B θ ht.time ht.region.1 hy hm hp hθ hb x]
  exact hg _ (hC.two_changes h hN ρ B θ hθ hd hb o u hq)

end Fine

end Atlas

end Exciton
