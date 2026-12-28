module

public import Exciton.JettyRepeat

/-! Transfer the strict charged bound to every sufficiently fine mesh on a fixed torus. -/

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

open Drift
variable {W J₀ : (Point N → ℝ) → ℝ}

def MeshBound (m : ℕ) (W J : (Point N → ℝ) → ℝ) (α : ℝ) :=
  (∑ f, W (gridAngle m f)) ≤ α * ∑ f, J (gridAngle m f)

theorem mesh_limit (h₁ : Invariant W) (h₂ : Invariant J₀)
    (hw : Continuous (fun t => W (unitAngle t))) (hj : Continuous (fun t => J₀ (unitAngle t)))
    (hp : ∀ θ, 0 < W θ) (hl : pinnedAvg W ≤ α * pinnedAvg J₀) :
    ∀ᶠ m : ℕ in atTop, MeshBound m W J₀ (2*α) := by
  have hs : pinnedAvg W < (2*α)*pinnedAvg J₀ := by linarith only [hl,pinned_pos hw hp]
  have hh := (grid_limit h₁ hw).eventually_lt ((grid_limit h₂ hj).const_mul (2*α)) hs
  filter_upwards [hh,eventually_gt_atTop 0] with m hm hm'
  rw [gridAvg,gridAvg,← mul_div_assoc] at hm
  exact ((div_lt_div_iff_of_pos_right (by positivity)).mp hm).le

theorem CoolingData.mesh (d : CoolingData K) (hd : Fintype.card ι = 2)
    (hw : regular N) (hb : broad N) (hc : Centered G α) (hr : Transmission x y G b.low χ)
    (P : ι → ℕ) :
    let U := lowWeight K P b.low
    ∀ᶠ m : ℕ in atTop, MeshBound m U (fun t => pairMode x y χ t * U t) (2*branchFactor x y) := by
  have hw' := low_invariant hc b K P
  have ht := low_continuous d hc b P
  exact mesh_limit hw' (fun θ a k => congrArg₂ (· * ·) (hr.invariant θ a k) (hw' θ a k))
    ht ((hr.pinned_cont d hc).mul ht) (fun _ => exp_pos _) (d.charged hd hw hb hc hr P)

end Exciton.Boreas.Vortex
