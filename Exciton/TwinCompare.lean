module

public import Exciton.TwinWalk

/-! Comparison at two successive planar scales. -/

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



variable {x₀ y₀ : Point N} {W : Finset (Point N)} {k₀ : ℕ}

variable {e d : ℕ} {τ : ℝ} {P : Wind N → ℂ}

variable {C : ℝ}
open Vortex

theorem read2_jump (hd : Fintype.card ι = 2) (hn : ∀ i, rad (n+1) ≤ N i) (hc : 0 ≤ C)
    (hu : ∀ m, n ≤ m → m ≤ n+1 → ∀ z, distance x z ≤ 2*rad (n+1) →
      ∀ i, |fd (read2 m u) i z| ≤ C / rad m) :
    |read2 (n+1) u x - read2 n u x| ≤ 10^19*C := by
  have hr := rad_mono (Nat.le_succ n)
  have hm (i) := hr.trans (hn i)
  have h₁ := read2_near hd hm (by positivity) x (Nat.mul_le_mul_left 2 hr)
    (hu _ (Nat.le_succ _) le_rfl)
  have h₂ := read2_near hd hn (by positivity) x le_rfl (hu n le_rfl (Nat.le_succ n))
  rw [abs_sub_comm,read2_switch] at h₁
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [rad_succ,Nat.cast_mul]
  have := rad_pos n
  push_cast
  field_simp
  linarith only [hc]

end Exciton.Boreas
