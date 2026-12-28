module

public import Exciton.HarborTest

/-! Subtract the constant after the absolutely convergent sums over integer faces and colors. -/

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

theorem Palette.difference {U : Type} (d : Palette N U D R) {u v : Raw N → ℝ}
    (ht : testable B D R (fun x => α*(u x - 8*v x) - v x))
    (hu : Summable (d.value u)) (hv : Summable (d.value v)) :
    (∑' a, d.value v a) ≤ α * ((∑' a, d.value u a) - 8*(∑' a, d.value v a)) := by
  have he : d.value (fun x => u x - 8*v x) = fun a => d.value u a - 8*d.value v a := by
    funext a
    unfold Palette.value
    ring
  have hh := d.single_bound (u:=fun x => u x-8*v x) ht (he.symm ▸ hu.sub (hv.mul_left 8)) hv
  rw [he,hu.tsum_sub (hv.mul_left 8),tsum_mul_left] at hh
  exact hh

variable {C : Type} [Fintype C] (d : Ink ι C D R)

theorem Ink.difference (hd : Fintype.card ι ≤ 3)
    (ht : testable B D R (fun v => α *
      (orbitTest A Λ (shell ψ) 0 v - 8*orbitTest A Λ (shell φ) 0 v) -
       orbitTest A Λ (shell φ) 0 v))
    (hz : Summable (d.term A Λ φ 0)) (hu : Summable (d.term A Λ ψ 0)) :
    d.massAt A Λ φ 0 ≤ α * (d.massAt A Λ ψ 0 - 8*d.massAt A Λ φ 0) := by
  let g (f : Wind N → ℝ) := drawIntegrand (d.palette N hd) A Λ f 0
  let e := components N C
  have hs (f : Wind N → ℝ) (h : Summable (d.term A Λ f 0)) : Summable (g f) := by
    apply e.summable_iff.mp
    rwa [show g f ∘ e = _ from d.expansion hd A Λ f 0]
  have he (f : Wind N → ℝ) : d.massAt A Λ f 0 = ∑' a, g f a := by
    rw [Ink.massAt,← d.expansion hd A Λ f 0]
    exact e.tsum_eq (g f)
  rw [he,he]
  exact (d.palette N hd).difference ht (hs _ hu) (hs _ hz)

end Exciton.Boreas.Vortex
