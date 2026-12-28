module

public import Exciton.CoveUnit

/-! Retain the central contribution after summing signed defect and winding terms. -/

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

variable {I : Type} [Fintype I] {d₀ : I → ℕ} {V : I → Label → Wind N}
    {f₀ : I → Label → ℝ} {c₀ : I → Point N}
    {T : Tail L J} {σ : I → Label} {r₀ : Wind N → ℝ}

variable {F₁ F₂ : ℕ → Finset (Point N)} {k : ℕ} {τ : Label}
    {z₀ : J × (ι → ℤ)}

variable {Z₀ M₀ C₀ : Wind N → ℝ} {S₀ : Wind N → Prop}


theorem Front.comparison [DecidableEq I] (h : Front A a x y c₀ d₀ V f₀)
    (hr : Outlook A a x y n r₀ F₁ F₂ X)
    (hs : SignalBound (whole A N) S₀ r₀ Z₀ M₀ C₀) (hz : 0 ≤ Z₀ 0)
    (hm : 3/4*Z₀ 0 ≤ M₀ 0) (ht : Ready B D R F L) (hc : Cold B D R Λ)
    (hn : n ≤ lastStage N)
    (hp : ∀ z, Admissible A c₀ d₀ (remnant A Λ T z))
    (hq : ∀ σ z, S₀ (Bath.total V σ + remnant A Λ T z))
    (hu : HasSum (fun z => ∑ σ, share A Λ V f₀ T Z₀ σ z) α)
    (hv : HasSum (fun z => ∑ σ, share A Λ V f₀ T C₀ σ z) β) :
    α ≤ 2*upkeep^(n+1)*β := by
  obtain ⟨b,hb,h₁⟩ := T.cost_sum ht hr.coeff hc hr.hb hn h.sparse
  have hp' := h.pieces (J:=J) (L:=L) (Λ:=Λ) hr hs hz
  have h₂ := dominant_term (g:=share A Λ V f₀ T Z₀) (h:=pieceCost A Λ T d₀ n)
    (K:=32*Z₀ 0) (fun _ => none) (T.base,0) hu hb
    (fun i z => by rw [mul_left_comm _ 32,← mul_assoc]; exact (hp' i T z (hp z) (hq i z)).1) (piece_unit ..)
  have h₃ := dominated_lower (g:=share A Λ V f₀ T C₀) (h:=pieceCost A Λ T d₀ n)
    (K:=32*(r₀ 0*Z₀ 0)) (fun _ => none) (T.base,0) hv hb
    (fun i z => by rw [mul_left_comm _ 32,← mul_assoc]; exact (hp' i T z (hp z) (hq i z)).2) (piece_unit ..)
  rw [h.unit] at h₂ h₃
  have hn₀ := hr.amp.nn 0
  have hz' := mul_nonneg hn₀ hz
  have hu' : α ≤ 6/5 * Z₀ 0 := by
    linarith only [h₂,hz,mul_le_mul_of_nonneg_right h₁ hz]
  have hv' : 3/5*(r₀ 0*Z₀ 0) ≤ β := by
    linarith only [hs.start,h₃,hz',mul_le_mul_of_nonneg_left hm hn₀,
      mul_le_mul_of_nonneg_right h₁ hz']
  exact hu'.trans (le_trans (by linarith only [mul_le_mul_of_nonneg_right hr.amp.low hz])
    (mul_le_mul_of_nonneg_left hv' (mul_nonneg (by norm_num) (pow_pos upkeep_pos _).le)))

end Exciton.Boreas.Vortex
