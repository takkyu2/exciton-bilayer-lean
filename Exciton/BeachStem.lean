module

public import Exciton.BeachBranch

/-! Auxiliary columns for a spatially uniform source and for the two point charges. -/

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

def stem (v : Point N → ℝ) : Wind N := pack fun x k => if k = sourceSlot ι then v x else 0

omit [Fintype ι] [∀ i, NeZero (N i)] in
@[simp] theorem col_stem (v : Point N → ℝ) (k : Slot ι) (x) :
    col (stem v) k x = if k = sourceSlot ι then v x else 0 := rfl

theorem stem_norm (u v : Point N → ℝ) :
    ‖weight u (stem v)‖^2 = ∑ z, (u z * v z)^2 := by
  simp [wind_norm,mul_ite,ite_pow]

def uniformSource (N : ι → ℕ) [∀ i, NeZero (N i)] : Wind N := stem (fun _ => 1/√(sizeR N))

def pointSource (x y : Point N) : Wind N := stem (fun z =>
  if z = x ∨ z = y then 1/10^15 else 0)

theorem uniform_still (A : ι → ℝ) (N : ι → ℕ) [∀ i, NeZero (N i)] :
    uniformSource N ∈ still A univ := by
  intro z _
  simp [ClosedAt,fd,divg,bd,mainCol,uniformSource,sourceSlot]

theorem point_still (A : ι → ℝ) (h : Beyond x y S) : pointSource x y ∈ still A S := by
  intro z hz
  obtain ⟨hx,hy⟩ := h z hz
  have he : ¬ (z = x ∨ z = y) := by
    rintro (rfl|rfl)
    · rw [distance_same] at hx; omega
    rw [distance_same] at hy; omega
  have hh (i) : ¬ (z + Torus.unit N i = x ∨ z + Torus.unit N i = y) := by
    rintro (hu|hu)
    · have hv := (along x z i).2
      rw [hu,distance_same] at hv
      omega
    have hv := (along y z i).2
    rw [hu,distance_same] at hv
    omega
  simp only [ClosedAt,fd,divg,bd,mainCol,pointSource,col_stem,he,hh,ite_false]
  simp [sourceSlot]

end Exciton.Boreas.Vortex
