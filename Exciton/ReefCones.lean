module

public import Exciton.ReefWound
public import Exciton.BeachAngle

/-! Extend a weight from all physical representatives with a uniform additive discrepancy. -/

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
variable {G : (Point N → ℝ) → ℝ} {T : ℝ}

def discrepancy (b d : Edge N → ℝ) := ∑ e, diluted N e.1 * |b e - d e|

theorem discrepancy_nonneg (b d : Edge N → ℝ) : 0 ≤ discrepancy b d := by
  unfold discrepancy diluted
  positivity

theorem discrepancy_self (b : Edge N → ℝ) : discrepancy b b = 0 := by simp [discrepancy]

theorem discrepancy_rev (b d : Edge N → ℝ) : discrepancy b d = discrepancy d b :=
  sum_congr rfl fun _ _ => by rw [abs_sub_comm]

theorem discrepancy_tri (b d a : Edge N → ℝ) :
    discrepancy b d ≤ discrepancy b a + discrepancy a d := by
  unfold discrepancy diluted
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le ..) (by positivity)

def cones (G : (Point N → ℝ) → ℝ) (b : Edge N → ℝ) : Set ℝ :=
  {v | v = 0 ∨ ∃ (d : Edge N → ℝ) (t : Point N → ℝ),
    Wound d t ∧ v = G t - discrepancy d b}

def extendMass (G : (Point N → ℝ) → ℝ) (b : Edge N → ℝ) := sSup (cones G b)

theorem cones_zero (G : (Point N → ℝ) → ℝ) (b : Edge N → ℝ) : 0 ∈ cones G b := Or.inl rfl

theorem cones_upper (h : ∀ t, G t ≤ 3/2) (b : Edge N → ℝ) :
    3/2 ∈ upperBounds (cones G b) := by
  rintro a (rfl|⟨d,t,_,rfl⟩)
  · norm_num
  exact (sub_le_self _ (discrepancy_nonneg d b)).trans (h t)

theorem extendMass_size (h : ∀ t, G t ≤ 3/2) (b : Edge N → ℝ) :
    extendMass G b ∈ Set.Icc (0:ℝ) (3/2) :=
  ⟨le_csSup ⟨_,cones_upper h b⟩ (cones_zero G b),
   csSup_le ⟨_,cones_zero G b⟩ (fun _ hv => cones_upper h b hv)⟩

theorem extendMass_one (h : ∀ t, G t ≤ 3/2) (b d : Edge N → ℝ) :
    extendMass G b ≤ extendMass G d + discrepancy b d := by
  refine csSup_le ⟨_,cones_zero G b⟩ ?_
  rintro a (rfl|⟨e,t,he,rfl⟩)
  · exact add_nonneg (extendMass_size h d).1 (discrepancy_nonneg ..)
  have hh : G t - discrepancy e d ≤ extendMass G d :=
    le_csSup ⟨_,cones_upper h d⟩ (Or.inr ⟨e,t,he,rfl⟩)
  linarith only [hh,discrepancy_tri e d b]

theorem extendMass_bound (h : ∀ t, G t ≤ 3/2) :
    SlopeControl (diluted N) (extendMass G) := by
  intro b d
  change _ ≤ discrepancy b d
  have he := extendMass_one h d b
  rw [discrepancy_rev] at he
  exact abs_le.mpr ⟨by linarith only [he],by linarith only [extendMass_one h b d]⟩

end Exciton.Boreas.Vortex
