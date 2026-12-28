module

public import Exciton.TwinWindow

/-! Commuting square averages with a local slope estimate. -/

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

theorem walk_local (hc : 0 ≤ C) (hu : ∀ z, distance o z ≤ r → ∀ i, |fd u i z| ≤ C)
    (h : Spread.Walk (grid (fun _ => 0)) n x y) (hh : distance o x + n ≤ r) :
    |u y-u x| ≤ n*C := by
  induction h with
  | stay => simpa using mul_nonneg (Nat.cast_nonneg _) hc
  | @step k x z y he _ ih =>
    have hs : |u z-u x| ≤ C ∧ distance o z + k ≤ r := by
      obtain ⟨⟨a,i⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := he
      · change distance o a + (k+1) ≤ r at hh
        change _ ∧ distance o (a+Torus.unit N i) + k ≤ r
        have := (along o a i).1
        exact ⟨hu a (by omega) i,by omega⟩
      rw [abs_sub_comm]
      change distance o (a+Torus.unit N i) + (k+1) ≤ r at hh
      change _ ∧ distance o a + k ≤ r
      have := (along o a i).2
      exact ⟨hu a (by omega) i,by omega⟩
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add (ih hs.2) hs.1)

theorem read2_near (hd : Fintype.card ι = 2) (hm : ∀ i, rad m ≤ N i)
    (hc : 0 ≤ C) (x : Point N) (hr : 2*rad m ≤ r)
    (hu : ∀ z, distance x z ≤ r → ∀ i, |fd u i z| ≤ C) :
    |read2 m u x - u x| ≤ 2*rad m*C := by
  have hrp := rad_pos m
  have he : (∑ _ ∈ window2 N m, u x) / (rad m:ℝ)^2 = u x := by
    rw [sum_const,nsmul_eq_mul,window2_card hd hm]
    field_simp
  have hh (z : Point N) (hz : z ∈ window2 N m) : |u (z+x)-u x| ≤ 2*rad m*C :=
    (walk_local hc hu (Spread.shortest _ x (z+x)) (by
      simpa [distance,Plane.rad] using (window2_radius hd hz x).trans hr)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast window2_radius hd hz x) hc)
  calc
    _ = |(∑ z ∈ window2 N m, (u (z+x)-u x)) / (rad m:ℝ)^2| := by
      rw [sum_sub_distrib,sub_div,he]; rfl
    _ ≤ _ := by
      rw [abs_div,abs_of_pos (by positivity : 0 < (rad m:ℝ)^2)]
      apply (div_le_iff₀ (by positivity)).mpr
      apply (abs_sum_le_sum_abs ..).trans
      apply (sum_le_card_nsmul _ _ _ hh).trans
      rw [nsmul_eq_mul,window2_card hd hm,mul_comm]


end Exciton.Boreas
