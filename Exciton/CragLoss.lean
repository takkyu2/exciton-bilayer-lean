module

public import Exciton.CragSymmetry

/-! Uniform centered loss for the unprojected raw integral, with all shifts and windings. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}

open Real
variable {c₀ : Point N} {f : Point N → ℝ} {G : ℕ → Finset (Point N)}

variable [DecidableEq I] {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}

variable {d₀ : I → ℕ} {k₀ : ℕ} {f₀ : I → T₀ → ℝ}

variable {φ : Wind N → ℝ} {g₀ : Wind N → Wind N}
    {H : Wind N → Wind N →ₗ[ℝ] Wind N}
variable [Fintype T₀] [Nonempty T₀]

variable {J : Type} [Fintype J] {j₀' : J} {r₀ : J × (ι → ℤ) → Wind N}
    {e₀ : J → ℝ} {θ : J → ι → ℝ}

def fullMass (l : List (Wind N)) (φ : Wind N → ℝ) (V : I → T₀ → Wind N) (f : I → T₀ → ℝ)
    (r : J × (ι → ℤ) → Wind N) (e : J → ℝ) (p : Wind N) (z : J × (ι → ℤ)) :=
  exp (e z.1) * pool l (addFields (Bath.total V) (Bath.total f) (shell φ)) (r z + p)

theorem Waves.loss (g : Waves A a c d₀ V) (h : Symmetric V f₀)
    (hφ : MildField φ α) (he : α ≤ 1/64) (he' : ∀ p, φ (-p) = φ p)
    (hh : Gap j₀' (whole A N ∘ r₀) e₀ θ) (hj : Fintype.card J ≤ 3)
    (hr : ∀ z, Admissible A c d₀ (r₀ z)) :
    ∃ l, Patch A univ l ∧
      (∀ p, Admissible A c d₀ p → Summable (fullMass l φ V f₀ r₀ e₀ p)) ∧
      ∀ p, Admissible A c d₀ p → ‖whole A N p‖ ≤ 1/4 →
        (∑' z, fullMass l φ V f₀ r₀ e₀ p z) + (∑' z, fullMass l φ V f₀ r₀ e₀ (-p) z) ≤
          (2-‖whole A N p‖^2/8) * ∑' z, fullMass l φ V f₀ r₀ e₀ 0 z := by
  obtain ⟨l,φ',g',H',hq,j,h₁,h₂⟩ := g.center h hφ he he'
  have hh' (z) : dot ((whole A N ∘ r₀) z) (g' 0) = 0 := h₂ _ (hr z)
  have hf (p) (hp : Admissible A c d₀ p) : fullMass l φ V f₀ r₀ e₀ p =
      fun z => exp (e₀ z.1) * shell φ' ((whole A N ∘ r₀) z + whole A N p) := by
    funext z
    rw [fullMass,h₁ _ ((hr z).add hp),map_add,Function.comp_apply]
  refine ⟨l,hq,fun p hp => ?_,fun p hp hs => ?_⟩
  · rw [hf _ hp]
    exact (hh.mass j le_rfl hh' _).summable
  rw [hf _ hp,hf _ hp.neg,hf _ (admissible_zero A c d₀),map_zero,map_neg]
  exact hh.loss j le_rfl hh' hj g.coef.dim (h₂ p hp) hs

end Exciton.Boreas
