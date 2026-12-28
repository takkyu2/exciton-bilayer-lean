module

public import Exciton.TwinDecay

/-! Compactly supported planar gradients at scales outside their support. -/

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

theorem rad_growth (hm : m ≤ n) : (2:ℝ)^n * rad m ≤ 2^m * rad n := by
  induction n,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [pow_succ,rad_succ,Nat.cast_mul]
    push_cast
    linarith only [ih,show (0:ℝ) ≤ 2^m * rad n by positivity]

theorem read2_exterior (hd : Fintype.card ι = 2) (hn : ∀ i, rad (n+1) ≤ N i)
    (hc : Coeff A) (hv : trim S (grad A u) = grad A u)
    (ht : (S.card:ℝ) ≤ (16*(rad (m+2):ℝ))^2) (hm : m ≤ n) (x : Point N) :
    |read2 (n+1) u x - read2 n u x| ≤ 10^19*(10^38*((2:ℝ)^m/2^n*‖grad A u‖)) := by
  apply read2_jump hd hn (by positivity)
  intro e he _ z _ i
  apply read2_slope (S:=S) hc (by positivity) z i
  · intro w hw
    have h : mainCol (grad A u) i w = 0 :=
      (congrArg (fun p => col p (.inl i) w) hv.symm).trans
        ((col_trim ..).trans (ite_eq_right hw))
    rw [main_grad] at h
    exact (mul_eq_zero.mp h).resolve_left (zero_lt_one.trans_le (hc.lo i)).ne'
  have hs : ((panel2 e z ∩ S).card:ℝ) ≤ S.card := by
    exact_mod_cast card_le_card inter_subset_right
  apply (mul_le_mul (hs.trans ht) (part_le ..) (part_nn ..) (by positivity)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_assoc (10^38:ℝ),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have ht' := (rad_growth hm).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr (rad_mono he)) (by positivity))
  rw [rad_succ,rad_succ]
  push_cast
  field_simp
  linarith only [ht',show (0:ℝ) ≤ 2^m * rad e by positivity]

end Exciton.Boreas
