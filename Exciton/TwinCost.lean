module

public import Exciton.TwinSum
public import Exciton.GaleLink

/-! Scale-independent evaluation on a new block of a planar potential. -/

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

theorem read2_cost (hd : Fintype.card ι = 2) (hn : ∀ i, rad n ≤ N i)
    (hc : Coeff A) (hv : Calm A S (grad A u)) (ht : m = 0 ∨ ball o (rad m) ⊆ S)
    (hm : m ≤ n) (hs : m = n ∨ ∃ T, trim T (grad A u) = grad A u ∧
      (T.card:ℝ) ≤ (16*(rad (m+2):ℝ))^2) :
    |read2 n u o - u o| ≤ 10^58*‖grad A u‖ := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hi := read2_inner hd (fun i => (rad_mono hm).trans (hn i)) hc hv a ht le_rfl
  rw [div_self (by positivity),one_mul] at hi
  have hh : |read2 n u o - read2 m u o| ≤ 2*10^57*‖grad A u‖ := by
    rcases hs with rfl|⟨T,ht,hv⟩
    · rw [sub_self,abs_zero]; positivity
    exact (read2_outer hd hn hc ht hv hm o).trans (sub_le_self _ (by positivity))
  exact (abs_sub_le _ _ _).trans ((add_le_add hh hi).trans
    (by linarith only [norm_nonneg (grad A u)]))

theorem read2_far (hd : Fintype.card ι = 2) (hn : ∀ i, rad n ≤ N i) (hc : Coeff A)
    (u : Point N → ℝ) (hr : distance x y ≤ 3*rad (n+1)) :
    |read2 n u x - read2 n u y| ≤ 3*10^18*‖grad A u‖ := by
  have hs (z : Point N) (i : ι) : |fd (read2 n u) i z| ≤ ‖grad A u‖ / rad n := by
    apply read2_slope (S:=univ) hc (by positivity) z i (by simp)
    rw [inter_univ,panel2_card hd hn,mul_pow]
    exact mul_le_mul_of_nonneg_left (part_le ..) (by positivity)
  rw [abs_sub_comm]
  refine (walk_scale (by positivity) hs (Spread.shortest _ x y)).trans ?_
  refine (mul_le_mul_of_nonneg_right (show (distance x y:ℝ) ≤ 3*rad (n+1)
    by exact_mod_cast hr) (by positivity)).trans ?_
  have := rad_pos n
  rw [rad_succ]
  push_cast
  exact le_of_eq (by field_simp; ring)

end Exciton.Boreas
