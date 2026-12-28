module

public import Exciton.CoveCharge

/-! A near shift fits inside a bounded number of extra charged scales. -/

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

variable {d₀ : I → ℕ} {f₀ : I → T₀ → ℝ}

theorem room_for_gap (m : ℕ) : 2*gap m ≤ rad (2*m+1) := by
  rw [gap,rad_succ,two_mul m,rad,rad,pow_add]
  have hh : 2^m ≤ (1000000000000000000:ℕ)^m := Nat.pow_le_pow_left (by decide) m
  linarith only [Nat.mul_le_mul_right (1000000000000000000^m) hh,
    show 0 ≤ 2^m * 1000000000000000000^m by positivity]

theorem Light.near_size (h : Light o m α p) (ha : α ≤ 1) : ‖p‖ ≤ (2:ℝ)^m := by
  obtain ⟨r,k,hk,_,he⟩ := h
  have hh := he.trans ((mul_le_of_le_one_left (by positivity) ha).trans
    (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ m)))
  linarith only [hh,norm_nonneg p]

theorem Light.near_trim (h : Light o m α p)
    (ho : distance o x < gap m ∨ distance o y < gap m) (hr : Rings S x y F G) :
    trim (both F G (2*m+2)) p = p := by
  obtain ⟨r,k,hk,hp,_⟩ := h
  apply wind_ext
  intro i z
  rw [col_trim]
  refine ite_eq_left_iff.mpr fun hz => (hp z ?_ i).symm
  by_contra! hh
  apply hz
  have he : 2*gap m ≤ rad (2*m+2) := (room_for_gap m).trans (rad_mono (Nat.le_succ _))
  have := (rad_mono (show r ≤ m by omega)).trans
    (show rad m ≤ gap m by have := gap_big m; omega)
  rcases ho with ho|ho
  · apply mem_union_left _ ((hr.left _).1 (mem_ball.mpr ?_))
    rw [rev] at ho
    exact (tri _ o _).trans (by omega)
  apply mem_union_right _ ((hr.right _).1 (mem_ball.mpr ?_))
  rw [rev] at ho
  exact (tri _ o _).trans (by omega)

theorem gain_double (k n : ℕ) : gain (2*k) n = (2:ℝ)^k * gain 0 n := by
  rw [gain,gain,Nat.mul_comm,pow_mul,sqrt_sq (by positivity),pow_zero,sqrt_one,
    ← mul_div_assoc,mul_one]

end Exciton.Boreas
