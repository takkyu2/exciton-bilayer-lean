module

public import Exciton.BeachRead

/-! Use both distance and volume scales to propagate the insertion error. -/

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

abbrev fieldWeight (F₁ F₂ : ℕ → Finset (Point N)) (n : ℕ) := weight (twinWeight F₁ F₂ n)

structure Reach (A : ι → ℝ) (x y : Point N) (n : ℕ) (S : Finset (Point N))
    (Z₁ : Set (Point N × ℕ)) (l₀ l₁ : List (Wind N))
    (F₁ F₂ : ℕ → Finset (Point N)) : Prop where
  rings : Rings S x y F₁ F₂
  safe : ∀ j, Keep S Z₁ (twinWeight F₁ F₂ j)
  start : Patch A S l₀
  finish : Patch A univ (l₀++l₁)
  path : ClearPath (Panel A S Z₁ l₀) (fieldWeight F₁ F₂ n) l₁
  bound : n ≤ extent N
  buffer : Beyond x y S

variable {A₁ : (Wind N → ℝ) → Wind N → ℝ} {H₀ : Wind N → Wind N →ₗ[ℝ] Wind N}

theorem Reach.correct (h : Reach A x y n S Z₁ l₀ l₁ F₁ F₂)
    (hr : TwoReadings z₁ z₂ f U₀ V₀) (hc : Controlled A x y z₁ z₂)
    (hm : Moving (tests A N) (Panel A S Z₁ l₀) H₀ H₁ (1/12500) ε (still A S) A₁
      (2*((extent N+1:ℕ):ℝ)))
    (hb : Base (Panel A S Z₁ l₀) φ G₁ H₁ ε) (he : ε ≤ 1/12000)
    (hf : Recorded (tests A N) H₀ (1/12500) z₁ 2 f)
    (ht : Paint (tests A N) H₀ (1/12500) z₂ U₀) :
    Corrects (fieldWeight F₁ F₂ n) φ (A₁ f) (dye A₁ V₀) l₁ (Boreas.gain 0 n) (n+1) := by
  obtain ⟨hz,hz',hw⟩ := hc
  have ha := hw _ _ _ h.rings n h.bound
  have hu := hw _ _ _ h.rings (extent N) le_rfl
  have hp := Boreas.gain_pos 0 n
  exact hm.corrects hb he h.path ((h.safe n).paired h.start) ((h.safe (extent N)).paired h.start)
    (still_inc _ (subset_univ _) hz) (hz' S h.buffer) (by norm_num : (0:ℝ) < 1000)
    (signalError_pos _) hu.1 hu.2 ha.1 (ha.2.trans (by unfold signalError; linarith only [hp]))
    hf ht hr.small hr.joint hr.close (mixed_error h.bound)

end Exciton.Boreas.Vortex
