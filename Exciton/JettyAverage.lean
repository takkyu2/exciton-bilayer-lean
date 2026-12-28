module

public import Exciton.JettyGrid

/-! Sum the mesh bounds for all phase sectors and convert to a normalized angular expectation. -/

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

theorem mesh_sum {I : Type} [Fintype I] {V U : I → (Point N → ℝ) → ℝ}
    (h : ∀ i, ∀ᶠ m : ℕ in atTop, MeshBound m (V i) (U i) α) :
    ∀ᶠ m : ℕ in atTop, MeshBound m (fun t => ∑ i, V i t) (fun t => ∑ i, U i t) α := by
  filter_upwards [eventually_all.mpr h] with m hm
  unfold MeshBound
  rw [sum_comm,sum_comm (f:=fun f i => U i (gridAngle m f)),mul_sum]
  exact sum_le_sum fun i _ => hm i

theorem MeshBound.mean [NeZero m] (h : MeshBound m W J₀ α)
    {V U : (Point N → ℝ) → ℝ} (hV : ∀ t, 0 < V t) (hβ : 0 ≤ β) (hα : 0 < α)
    (hu : ∀ t, V t ≤ 2 * (β*W t))
    (he : ∀ t, V t * U t = β*J₀ t) :
    1/(2*α) ≤ angularMean m V U := by
  have ht : 0 < ∑ f, V (gridAngle m f) := sum_pos (fun _ _ => hV _) univ_nonempty
  rw [angularMean,div_le_div_iff₀ (by positivity) ht,one_mul]
  simp_rw [he]
  rw [← mul_sum]
  refine (sum_le_sum fun f _ => hu (gridAngle m f)).trans ?_
  rw [← mul_sum,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hβ)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Exciton.Boreas.Vortex
