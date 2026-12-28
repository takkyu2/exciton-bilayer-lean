module

public import Exciton.BeachSignal

/-! Locate the last distant label and verify the two endpoints survive its integration. -/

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

variable {c₀ : I → Point N} {d₀ : I → ℕ} {Y₀ : Set (Point N)}
    {V : I → Label → Wind N} {f₀ : I → Label → ℝ}

omit [DecidableEq ι] in
theorem remote_done (ho : Outlying c₀ d₀ Y₀) (hx : x ∈ Y₀) :
    prior d₀ (extent N + 1) = univ := by
  apply eq_univ_of_forall
  intro i
  have hh := rank_gap ((ho i x hx).trans (distance_sum _ _))
  rw [prior_iff,extent]
  unfold clock at hh
  omega

omit [DecidableEq ι] [∀ i, NeZero (N i)] [Fintype I] in
theorem remote_off (ho : Outlying c₀ d₀ Y₀) (hx : x ∈ Y₀) (hs : Seen c₀ d₀ m S Z₁) :
    x ∉ S := by
  intro hh
  obtain ⟨i,_,hi⟩ := hs.cover x hh
  have := (gap_big _).trans ((ho i x hx).trans hi)
  have := rad_pos (clock (d₀ i))
  omega

omit [Fintype I] in
theorem remote_buffer (ho : Outlying c₀ d₀ Y₀) (hx : x ∈ Y₀) (hy : y ∈ Y₀)
    (hs : Seen c₀ d₀ m S Z₁) : Beyond x y S := by
  intro z hz
  obtain ⟨i,_,hi⟩ := hs.cover z hz
  have he (u : Point N) (hu : u ∈ Y₀) : 1 < distance u z := by
    have := (gap_big _).trans ((ho i u hu).trans (tri (c₀ i) z u))
    have := rad_pos (clock (d₀ i))
    rw [rev]
    omega
  exact ⟨he x hx,he y hy⟩

theorem fields_even [DecidableEq I] (hs : Symmetric V f₀) (hφ : ∀ p, φ (-p) = φ p)
    (p : Wind N) :
    addFields (Bath.total V) (Bath.total f₀) (shell φ) (-p) =
      addFields (Bath.total V) (Bath.total f₀) (shell φ) p := by
  obtain ⟨τ,h₁,h₂⟩ := hs
  let e : Equiv.Perm (I → Label) := Equiv.piCongrRight τ
  have h₃ (σ : I → Label) : Bath.total V (e σ) = -Bath.total V σ := by
    rw [Bath.total,Bath.total,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => h₁ i (σ i)
  have h₄ (σ : I → Label) : Bath.total f₀ (e σ) = Bath.total f₀ σ :=
    sum_congr rfl fun i _ => h₂ i (σ i)
  exact addFields_flip e h₃ h₄ hφ LinearMap.id p

end Exciton.Boreas.Vortex
