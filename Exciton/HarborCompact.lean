module

public import Exciton.HarborEdge
public import Exciton.GaleCompact

/-! A lower bound on the charged angle integral at fixed couplings and fixed box. -/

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

variable {H₀ : Pinned N ℝ → ℝ}

theorem CoolingData.charge_sum (d : CoolingData K) (hd : Fintype.card ι = 2)
    (hw : regular N) (hb : broad N) (hc : Centered G α) (hr : Transmission x y G b.low χ)
    (he : d.tuned.ink.edgeSum d.axes d.Λ (lowFee b d.arcs) 0 H₀) :
    (∫ t in cube (Free N), H₀ t) ≤
      branchFactor x y * ∫ t in cube (Free N), pairMode x y χ (unitAngle t) * H₀ t := by
  have hφ := hc.extend b d.room
  obtain ⟨Z,hz⟩ := hr.carry
    (hφ.window 0 (Saddle.mem.mpr (by norm_num))).envelope.1 hφ.least.envelope.1
  have hs := hz.small d.axes d.Λ x y
  have h₁ := d.tuned.ink.angle_sum hφ.least.1 he
  have h₂ := d.tuned.ink.angle_sum (hs.continuous hφ.least.1)
    (hz.edge d.tuned d.ratios d.low.positive d.tuned.ink he x y)
  have ht := d.tuned.ink.difference d.ratios.dim (transmitted_test d hd hw hb hc hr hz)
    h₁.summable h₂.summable
  rw [Ink.massAt,Ink.massAt,h₁.tsum_eq,h₂.tsum_eq] at ht
  have hu := cube_int he.1
  have hv : IntegrableOn (fun t => pairMode x y χ (unitAngle t) * H₀ t) (cube (Free N)) :=
    cube_int ((hz.real_cont d.tuned d.ratios d.low.positive x y).mul he.1)
  simp only [add_mul] at ht
  rw [integral_add (hu.const_mul 8) hv,integral_const_mul,add_sub_cancel_left] at ht
  exact ht

theorem CoolingData.charged (d : CoolingData K) (hd : Fintype.card ι = 2)
    (hw : regular N) (hb : broad N) (hc : Centered G α)
    (hr : Transmission x y G b.low χ) (P : ι → ℕ) :
    (∫ t in cube (Free N), lowWeight K P b.low (unitAngle t)) ≤
      branchFactor x y * ∫ t in cube (Free N),
        pairMode x y χ (unitAngle t) * lowWeight K P b.low (unitAngle t) := by
  have hz := d.tuned.for_angles (low_period hc b d.arcs) (low_cont hc b d.room) 0
  rw [flat_zero,← low_read] at hz
  simpa only [Function.comp_apply,gauge_angles d.root P] using d.charge_sum hd hw hb hc hr hz

end Exciton.Boreas.Vortex
