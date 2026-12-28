module

public import Exciton.TwinOuter

/-! Summability toward each end of a planar block. -/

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

theorem read2_inner (hd : Fintype.card ι = 2) (hn : ∀ i, rad n ≤ N i)
    (hc : Coeff A) (hv : Calm A S (grad A u)) (ha : ι)
    (ht : n = 0 ∨ ball o (rad n) ⊆ S) (hm : m ≤ n) :
    |read2 m u o - u o| ≤ 2*10^19*((2:ℝ)^m/2^n*‖grad A u‖) := by
  induction m with
  | zero => rw [read2_zero,sub_self,abs_zero]; positivity
  | succ m ih =>
    have hh := read2_local hd (fun i => (rad_mono hm).trans (hn i)) hc hv
      (ht.resolve_left (by omega)) (hn ha) hm
    refine (abs_sub_le _ _ _).trans ((add_le_add hh (ih (by omega))).trans ?_)
    rw [pow_succ (2:ℝ) m]
    exact le_of_eq (by ring)

theorem read2_outer (hd : Fintype.card ι = 2) (hn : ∀ i, rad n ≤ N i)
    (hc : Coeff A) (hv : trim S (grad A u) = grad A u)
    (ht : (S.card:ℝ) ≤ (16*(rad (m+2):ℝ))^2) (hm : m ≤ n) (o : Point N) :
    |read2 n u o - read2 m u o| ≤
      2*10^57*‖grad A u‖ - 2*10^57*((2:ℝ)^m/2^n*‖grad A u‖) := by
  induction n,hm using Nat.le_induction with
  | base => rw [sub_self,abs_zero,div_self (by positivity),one_mul,sub_self]
  | succ n he ih =>
    have hh := read2_exterior hd hn hc hv ht he o
    have hi := ih fun i => (rad_mono (Nat.le_succ _)).trans (hn i)
    refine (abs_sub_le _ _ _).trans ((add_le_add hh hi).trans ?_)
    rw [pow_succ (2:ℝ) n]
    exact le_of_eq (by ring)

end Exciton.Boreas
