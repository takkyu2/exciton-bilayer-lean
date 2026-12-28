module

public import Exciton.ReadSignals
public import Exciton.KnotStable

/-! Time subdivision removed. Exact angular matrix traces have a zero-free central band with local relative control. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}


open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}
open Census
open Filter Topology
variable {a : ℝ}
open Knots
variable {A L : Finset (Point N)} {η : ℝ}
open Reservoir
variable {t₁ C₁ : ℝ}

theorem entire (E : Type) [Fintype E] : Whole (univ : Finset E).toList :=
  ⟨nodup_toList _,by simp⟩

include hN in
theorem stability (hC : Calibrated d s r hu hw a F C₁ ε η)
    (ht : withinArc d s r a F C₁ t₁)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) (hl : Whole l₀) :
    Stable adjacent (activeSet h hu hw ρ B t₁ θ l₀ a F) 6 η
      (ratioAt h hu hw ρ B t₁ θ a F) := by
  refine ⟨knot h hu hw hN ρ B θ l₀ hC ht hl hz hB,?_⟩
  have hh := cosine_limit h hu hw hN ρ B θ l₀ hC.time.le hC.field hC.error.err hC.rates
    hC.offset hl hz 0 t₁
  have hn := standard_ne h hu hw B θ hC ht hz hB
  refine (hh.div_const (standard h hu hw B t₁ θ a F)).congr ?_
  intro n
  have hx := rescale h hu hw ρ B θ l₀ hC ht hz hB n
  dsimp only [drivenHeat] at hx
  rw [hx]
  simp only [Complex.ofReal_zero,zero_mul,neg_zero,Complex.exp_zero,one_mul,mul_div_cancel_left₀ _ hn]

include hN in
theorem ratio_live (hC : Calibrated d s r hu hw a F C₁ ε η)
    (ht : withinArc d s r a F C₁ t₁)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) :
    ratioAt h hu hw ρ B t₁ θ a F ≠ 0 :=
  (stability h hu hw hN ρ B θ _ hC ht hz hB (entire _)).live

include hN in
theorem angular_live (hC : Calibrated d s r hu hw a F C₁ ε η)
    (ht : withinArc d s r a F C₁ t₁)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) :
    angular h hu hw ρ B t₁ θ a F ≠ 0 := by
  have hh := ratio_live h hu hw hN ρ B θ hC ht hz hB
  intro he
  simp [ratioAt,he] at hh

theorem angular_eq (hC : Calibrated d s r hu hw a F C₁ ε η)
    (ht : withinArc d s r a F C₁ t₁)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) :
    angular h hu hw ρ B t₁ θ a F =
      idealValue h hu hw ρ θ a F * standard h hu hw B t₁ θ a F * ratioAt h hu hw ρ B t₁ θ a F := by
  have hn := standard_ne h hu hw B θ hC ht hz hB
  have hi : idealValue h hu hw ρ θ a F ≠ 0 := Complex.exp_ne_zero _
  rw [ratioAt]
  field_simp

end Atlas

end Exciton
