module

public import Exciton.ReadAssign
public import Exciton.ReadGaussian

/-! Checking the finite coefficient estimates for the actual angular samples with two arbitrary ladder insertions. -/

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

theorem twin_bound {u v w : ℂ} (hv : v ≠ 0)
    (h₁ : ‖v / u - 1‖ ≤ 3*(η*2^6)) (h₂ : ‖w / v - 1‖ ≤ 3*(η*2^6))
    (ht : η * 2^6 ≤ 1/4) :
    ‖w/u - 1‖ ≤ 576*η := by
  have hm : ‖v/u‖ ≤ 2 := by
    have hh := norm_sub_norm_le (v/u) (1:ℂ)
    rw [norm_one] at hh
    linarith
  rw [show w/u - 1 = (w/v - 1)*(v/u)+(v/u-1) by
    rw [sub_mul,one_mul,div_mul_div_cancel₀ hv]; ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_left hm (norm_nonneg (w/v - 1))]

namespace Fine
variable {hu : 0 < U} {hw : 0 < w}
variable (hC : Fine d s r hu hw a F K ε η)
include hC

include hN in
theorem shape (he : ∀ i, Even (side s r i * N i)) (hr : ∀ i, (θ i).im = 0)
    (hδ : 0 < δ) (hd : 6*ε + 576*η ≤ δ) (hs : δ ≤ 1/1000000) :
    Glide.Shape (packetValue h hu hw ρ (noneAt N) θ a F) (Fintype.card (Point N))
      δ (spanR d s r a F) := by
  have h₁ := hC.base.error.err
  have h₂ := hC.base.error.scale
  exact ⟨by positivity,hδ,hs,hC.base.region.1,packet_entire h hu hw ρ (noneAt N) θ a F,
    hC.gaussian h hN ρ (noneAt N) θ (by simp [hr]) none_clear (by linarith),
    fun x _ => real_origin h hu hw hN ρ θ he hC.base hr x,
    fun _ h₁ h₂ h₃ => hC.far h hN ρ (noneAt N) θ h₁ h₂ h₃ (by simp [hr]) none_clear⟩

include hN in
theorem two_changes (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1)
    (hd : 6*ε + 576*η ≤ δ) (hb : clear B)
    (o p : Point N) (hq : ∀ i, i ≠ o → i ≠ p → B i = none) :
    Glide.Close (packetValue h hu hw ρ (noneAt N) θ a F) (packetValue h hu hw ρ B θ a F)
      (Fintype.card (Point N)) δ (spanR d s r a F) := by
  refine ⟨?_,fun _ h₁ h₂ h₃ => hC.far h hN ρ B θ h₁ h₂ h₃ hθ hb⟩
  intro z hz
  let A : Point N → Option Letter := fun i => if i=o then B i else none
  have ha : clear A := by
    intro i
    by_cases hi : i=o
    · simpa [A,hi] using hb o
    exact Or.inl (ite_eq_right hi)
  have h₀ := hC.stable_packet h hN ρ A θ hz hθ ha
  have h₁ := hC.switch h hN ρ (noneAt N) θ A hz hθ none_clear ha o
    (fun _ hi => (ite_eq_right hi).symm)
  have h₂ := hC.switch h hN ρ A θ B hz hθ ha hb p (by
    intro i hi
    by_cases hh : i=o
    · exact ite_eq_left hh
    exact (ite_eq_right hh).trans (hq i hh hi).symm)
  exact (twin_bound h₀ h₁ h₂ hC.base.error.tiny).trans (by linarith [hC.base.error.err])

end Fine

end Atlas

end Exciton
