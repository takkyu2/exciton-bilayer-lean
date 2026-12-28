module

public import Exciton.FloeStable

/-! Eliminate the scalar source on a branch before summing positive mixtures. -/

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

open Saddle
variable {ξ η τ : ℝ} {φ₀ : Wind N → ℝ} {Φ : ℝ → Wind N → ℝ} {C : ℝ → ℝ}

def fallFactor (r : ℝ) := (2-r/8)*(1+leakage)*(1+leakage)

theorem Ready.canonical (h : Ready B D R F L) (hc : Cold B D R Λ) (hb : broad N)
    (hs : Suite A Λ a F c e) (hφ : Extended Φ φ ψ C)
    (hp : Admissible A c (genAt F) p) (hn : ‖whole A N p‖ ≤ 1/4) :
    orbitMass A Λ φ (L++F.map Prod.snd) p + orbitMass A Λ φ (L++F.map Prod.snd) (-p) ≤
      fallFactor (‖whole A N p‖^2) * orbitMass A Λ φ (L++F.map Prod.snd) 0 := by
  let d := hs.domain hc hb
  obtain ⟨x,hx,h₁⟩ := hφ.toBand.common d (hφ.stable d hc.positive hs)
  obtain ⟨J,hJ,⟨T⟩⟩ := h.tail
  have h₂ := d.center_le hs T hφ.least.envelope (fun x => (shell_pos ..).le) 0
  have h₃ := h.dip hc hb hs (hφ.localize x hx) (hφ.window _ hx) (hφ.even _ hx) hp hn
  have h₄ := d.full_le (L:=L++F.map Prod.snd) hφ.least.envelope (hφ.window _ hx).envelope
    (hφ.toBand.below hx)
  simp only [one_mul] at h₄
  have hk : 0 ≤ 2-‖whole A N p‖^2/8 := by nlinarith [norm_nonneg (whole A N p)]
  have hu : 0 ≤ 1+leakage := by norm_num [leakage]
  refine ((add_le_add (h₄ p) (h₄ (-p))).trans h₃).trans ?_
  rw [fallFactor,mul_assoc _ (1+leakage) (orbitMass ..)]
  exact mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left h₂ hu)) (mul_nonneg hk hu)

end Exciton.Boreas.Vortex
