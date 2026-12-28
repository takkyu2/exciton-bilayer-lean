module

public import Exciton.HarborFund

/-! Pass from one charged branch to every signed packet mixture, retaining an explicit subtraction. -/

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

theorem transmitted_test (d : CoolingData K) (hd : Fintype.card ι = 2)
    (hw : regular N) (hb : broad N) (hc : Centered G α)
    (hr : Transmission x y G b.low χ) (hz : Carried d.arcs χ Z) :
    let φ := lowFee b d.arcs
    let f := phaseRead d.axes d.Λ x y Z
    testable d.stop d.D d.R (fun v => branchFactor x y *
      (orbitTest d.axes d.Λ (shell (funded φ f)) 0 v -
        8*orbitTest d.axes d.Λ (shell φ) 0 v) - orbitTest d.axes d.Λ (shell φ) 0 v) := by
  intro φ f L hg hl
  apply (decompose d.ratios.dim d.low.start (last_covers N) hg hl).nonneg
  intro M hm
  obtain ⟨F,L,hu,hf⟩ := to_ready hd.ge d.ratios d.low hw hm
  obtain ⟨i,_,_⟩ := axes hd.ge
  obtain ⟨c,e,hs⟩ := hu.suite hd.ge d.ratios d.low hw i
  have he : SmallCharge f := hz.small _ _ _ _
  have hj : Tame φ := (hc.extend b d.room).least
  have ht (g : Wind N → ℝ) :
      combined d.axes d.Λ M g 0 = combined d.axes d.Λ (L++F.map Prod.snd) g 0 :=
    hf _ (orbit_restricted d.axes d.Λ g 0)
  have hv : combined d.axes d.Λ M (shell φ) 0 ≤ branchFactor x y *
      combined d.axes d.Λ M (observed φ f) 0 := by
    rw [ht,ht (observed φ f)]
    exact hu.transmit d hd hw hb hc hr hz
  unfold combined at hv
  rw [he.orbit (hs.domain d.low hb) hj] at hv
  rw [readout_slope,sub_nonneg]
  exact hv

end Exciton.Boreas.Vortex
