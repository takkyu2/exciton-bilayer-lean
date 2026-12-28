module

public import Exciton.GaleScoop

/-! A uniform evaluation bound for potential differences on the cubic three-torus. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {A : ι → ℝ} {u v : Point N → ℝ} {C : ℝ}


theorem scoop_bound (hd : Fintype.card ι = 3) (hn : ∀ i, 4^n ≤ N i)
    (ha : Coeff A) (hu : ‖grad A u‖ ≤ 1) (x : Point N) :
    |scoop n u x - u x| ≤ 26 - 26 / (2:ℝ)^n := by
  induction n with
  | zero =>
    have hb : block N 0 = {0} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_image.mpr ⟨fun _ => ⟨0,by simp⟩,mem_univ _,by ext i; simp⟩,?_⟩
      intro z hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      funext i
      simp
    simp [scoop,hb]
  | succ n ih =>
    have hm (i : ι) : 4^n ≤ N i := (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans (hn i)
    refine (abs_sub_le _ _ _).trans ((add_le_add (scoop_jump hd hn ha hu x) (ih hm)).trans ?_)
    rw [pow_succ (2:ℝ) n]
    exact le_of_eq (by ring)

omit [DecidableEq ι] [Fintype ι] in
theorem widest_cube (N : ι → ℕ) [∀ i, NeZero (N i)] (a : ι) :
    ∃ n, (∀ i, 4^n ≤ N i) ∧ ∃ i, N i < 4^(n+1) := by
  classical
  have he : ∃ k : ℕ, ∃ i, N i < 4^k := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (N a) (by decide : 1 < (4:ℕ))
    exact ⟨n,a,hn⟩
  obtain ⟨i,hi⟩ := Nat.find_spec he
  have hz : 0 < Nat.find he := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,pow_zero] at hi
    have := NeZero.pos (N i)
    omega
  refine ⟨Nat.find he - 1,fun j => ?_,i,by rwa [Nat.sub_add_cancel hz]⟩
  exact le_of_not_gt fun h => Nat.find_min he (Nat.sub_lt hz (by decide)) ⟨j,h⟩

theorem cube_eval (hd : Fintype.card ι = 3) (hw : regular N) (ha : Coeff A)
    (hu : ‖grad A u‖ ≤ 1) (x y : Point N) : |u x - u y| ≤ 64 := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  obtain ⟨n,hn,i,hi⟩ := widest_cube N a
  have hs : distance y x ≤ 12*4^n := by
    have hh : distance y x ≤ ∑ j, N j :=
      sum_le_sum fun j _ => (min_le_left _ _).trans (ZMod.val_lt _).le
    rw [pow_succ] at hi
    have := hw i
    omega
  have hl : |scoop n u x - scoop n u y| ≤ 12 := by
    refine (walk_scale (by positivity) (scoop_step hd hn ha hu) (Spread.shortest _ y x)).trans ?_
    refine (mul_le_mul_of_nonneg_right (show (distance y x:ℝ) ≤ 12*4^n by exact_mod_cast hs)
      (by positivity)).trans ?_
    rw [show (4:ℝ)^n = ((2:ℝ)^n)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num]
    field_simp
    have ht := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)
    nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg ((2:ℝ)^n))]
  have hx := scoop_bound hd hn ha hu x
  have hy := scoop_bound hd hn ha hu y
  rw [abs_sub_comm] at hx
  refine (abs_sub_le _ _ _).trans ((add_le_add hx ((abs_sub_le _ _ _).trans
    (add_le_add hl hy))).trans ?_)
  linarith [show 0 ≤ 26/(2:ℝ)^n by positivity]

end Exciton.Boreas.Vortex
