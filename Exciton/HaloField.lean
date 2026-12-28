module

public import Exciton.HelixAction
public import Exciton.CircleCost

/-! Uniform holomorphic estimates for ratios of restricted Fock readings. -/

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
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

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

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

variable {φ : Point N → ℂ}

open Knots
variable {i : Point N} {k₀ : ℕ}

variable {j : Point N} {x y x' y' : ℂ}

variable {f g : (Point N → ℂ) → ℂ} {b₀ : ℝ}

def coverBand (θ : Point N → ℂ) := ∀ o, |(θ o).im| ≤ 1

structure LiveField (f : (Point N → ℂ) → ℂ) : Prop where
  active : ∀ θ, coverBand θ → f θ ≠ 0
  line : ∀ (X : ℂ → Point N → ℂ) (S : Set ℂ),
    (∀ i, Differentiable ℂ (X · i)) → (∀ z ∈ S, coverBand (X z)) →
      DifferentiableOn ℂ (fun z => f (X z)) S

def logged (f : (Point N → ℂ) → ℂ) (t : Point N → ℝ) := Real.log ‖f (realLift t)‖

section
omit [∀ i, NeZero (N i)]

theorem LiveField.div (hf : LiveField f) (hg : LiveField g) :
    LiveField (fun x => f x/g x) :=
  ⟨fun x hx => div_ne_zero (hf.active x hx) (hg.active x hx),
    fun X S hX hs => (hf.line X S hX hs).div (hg.line X S hX hs)
      fun z hz => hg.active _ (hs z hz)⟩

theorem LiveField.log_div (hf : LiveField f) (hg : LiveField g) (t : Point N → ℝ) :
    logged (fun x => f x/g x) t = logged f t - logged g t := by
  have ht : coverBand (realLift t) := by simp [coverBand,realLift]
  rw [logged,norm_div,Real.log_div (norm_ne_zero_iff.mpr (hf.active _ ht))
    (norm_ne_zero_iff.mpr (hg.active _ ht))]
  rfl

theorem LiveField.read_bound (hf : LiveField f) (hs : b₀ ≤ 1/2)
    (he : ∀ t, coverBand t → ‖f t - 1‖ ≤ b₀) (x : Point N → ℝ) :
    |logged f x| ≤ 2*b₀ := by
  have ht : coverBand (realLift x) := by simp [coverBand,realLift]
  exact (log_near (hf.active _ ht) ((he _ ht).trans hs)).trans
    (mul_le_mul_of_nonneg_left (he _ ht) zero_le_two)

theorem LiveField.flat (hf : LiveField f) (hs : b₀ ≤ 1/32)
    (he : ∀ t, coverBand t → ‖f t - 1‖ ≤ b₀) :
    FlatBound (logged f) (fun _ _ => 128*b₀) := by
  intro t i j u v hu hv
  let A := fun x y => f (motion (realLift t) i j x y)
  have hb x (hx : x ∈ Knots.inner) y (hy : y ∈ Knots.inner) :
      coverBand (motion (realLift t) i j x y) := motion_strip (by simp [realLift]) i j hx hy
  have hh x (hx : x ∈ Knots.inner) y (hy : y ∈ Knots.inner) :
      ‖crossTerm A x y - 1‖ ≤ 16*b₀ := by
    refine (compare_near (compare_near (he _ (hb x hx y hy)) (he _ (hb 0 Knots.origin y hy))
      (by linarith)) (compare_near (he _ (hb x hx 0 Knots.origin))
        (he _ (hb 0 Knots.origin 0 Knots.origin)) (by linarith)) (by linarith)).trans_eq ?_
    ring
  have h₁ (y) (hy : y ∈ Knots.inner) : DifferentiableOn ℂ (A · y) Knots.inner := by
    apply hf.line (fun x => motion (realLift t) i j x y) _ _ (fun x hx => hb x hx y hy)
    intro o; unfold motion; split <;> fun_prop
  have h₂ (x) (hx : x ∈ Knots.inner) : DifferentiableOn ℂ (A x) Knots.inner := by
    apply hf.line (motion (realLift t) i j x) _ _ (hb x hx)
    intro o; unfold motion; split <;> split <;> fun_prop
  have hm := log_crossed (f:=A) h₁ h₂ (fun x hx y hy => hf.active _ (hb x hx y hy))
    hh (by linarith) (u:=u) (v:=v) (in_inner.mpr (by simpa using hu))
      (in_inner.mpr (by simpa using hv))
  simp only [Knots.diff,logged]
  unfold A realLift at hm
  unfold realLift
  simpa only [← Complex.ofReal_zero,motion_real,Pi.single_zero,add_zero,Complex.norm_real,
    Real.norm_eq_abs,show 8*(16*b₀) = 128*b₀ by ring] using hm

end
end Tide

end Atlas

end Exciton
