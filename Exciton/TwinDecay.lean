module

public import Exciton.TwinCompare
public import Exciton.TwinEdges

/-! Energy decay for a harmonic block and the resulting oscillation of interior averages. -/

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

theorem Calm.decay (hv : Calm A S p) (ht : ball o (rad n) ⊆ S) (ha : rad n ≤ N a)
    (hc : Coeff A) (hm : m ≤ n) :
    localSq o (4*rad m) p ≤ ((2:ℝ)^m / 2^n * ‖p‖)^2 := by
  induction hm using Nat.decreasingInduction with
  | self =>
    rw [div_self (by positivity),one_mul]
    exact part_le ..
  | of_succ m he ih =>
    have hr := rad_mono (show m+1 ≤ n from he)
    have h := hv.small ((ball_inc _ hr).trans ht) hc a (hr.trans ha)
      (show jump*(4*rad m) ≤ rad (m+1) by unfold jump; rw [rad_succ]; omega) (by
        have := rad_pos m; omega)
    have hh := part_inc (ball_inc o (show rad (m+1) ≤ 4*rad (m+1) by omega)) p
    change localSq o _ _ ≤ localSq o _ _ at hh
    have h₀ : 0 ≤ localSq o (4*rad m) p := part_nn ..
    rw [pow_succ (2:ℝ) m] at ih
    rw [div_eq_mul_inv] at ih ⊢
    linarith only [h,hh,ih,h₀]

theorem read2_local (hd : Fintype.card ι = 2) (hn : ∀ i, rad (m+1) ≤ N i)
    (hc : Coeff A) (hv : Calm A S (grad A u)) (ht : ball o (rad n) ⊆ S)
    (ha : rad n ≤ N a) (hm : m < n) :
    |read2 (m+1) u o - read2 m u o| ≤ 10^19*((2:ℝ)^(m+1)/2^n * ‖grad A u‖) := by
  apply read2_jump hd hn (by positivity)
  intro e _ he z hz i
  apply read2_slope (S:=univ) hc (by positivity) z i (by simp)
  rw [inter_univ,panel2_card hd (fun i => (rad_mono he).trans (hn i)),mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (part_inc ?_ _).trans (hv.decay ht ha hc hm)
  intro w hw
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  apply mem_ball.mpr
  have := (window2_radius hd hb z).trans (Nat.mul_le_mul_left 2 (rad_mono he))
  exact (tri o z _).trans (by omega)

end Exciton.Boreas
