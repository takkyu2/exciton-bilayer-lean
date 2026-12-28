module

public import Exciton.GaleBlock

/-! Comparison of averages by commuting translations, with a summable three-dimensional cost. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {A : ι → ℝ} {u v : Point N → ℝ} {C : ℝ}


omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem walk_scale (hc : 0 ≤ C) (hu : ∀ x i, |fd u i x| ≤ C)
    (h : Spread.Walk (grid (fun _ => 0)) n x y) : |u y-u x| ≤ n*C := by
  induction h with
  | stay => simpa using mul_nonneg (Nat.cast_nonneg _) hc
  | @step k x z y he _ ih =>
    have hs : |u z-u x| ≤ C := by
      obtain ⟨⟨a,i⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := he
      · exact hu _ _
      rw [abs_sub_comm]
      exact hu _ _
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add ih hs)

omit [∀ i, NeZero (N i)] in
theorem scoop_switch (m n : ℕ) (u : Point N → ℝ) (x : Point N) :
    scoop m (scoop n u) x = scoop n (scoop m u) x := by
  simp only [scoop,← sum_div,div_div]
  rw [sum_comm,mul_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [add_left_comm]

theorem scoop_near (hd : Fintype.card ι = 3) (hm : ∀ i, 4^m ≤ N i)
    (hc : 0 ≤ C) (hu : ∀ x i, |fd u i x| ≤ C) (x : Point N) :
    |scoop m u x - u x| ≤ 3*4^m*C := by
  have he : (∑ _ ∈ block N m, u x) / ((2:ℝ)^m)^6 = u x := by
    rw [sum_const,nsmul_eq_mul,block_card hd hm]
    field_simp
  have hh (z : Point N) (hz : z ∈ block N m) : |u (z+x)-u x| ≤ 3*4^m*C :=
    (walk_scale hc hu (Spread.shortest _ x (z+x))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast block_radius hd hz x) hc)
  calc
    _ = |(∑ z ∈ block N m, (u (z+x)-u x)) / ((2:ℝ)^m)^6| := by
      rw [sum_sub_distrib,sub_div,he]; rfl
    _ ≤ _ := by
      rw [abs_div,abs_of_pos (by positivity : 0 < ((2:ℝ)^m)^6)]
      apply (div_le_iff₀ (by positivity)).mpr
      apply (abs_sum_le_sum_abs ..).trans
      apply (sum_le_card_nsmul _ _ _ hh).trans
      rw [nsmul_eq_mul,block_card hd hm,mul_comm]

theorem scoop_jump (hd : Fintype.card ι = 3) (hn : ∀ i, 4^(n+1) ≤ N i)
    (ha : Coeff A) (hu : ‖grad A u‖ ≤ 1) (x : Point N) :
    |scoop (n+1) u x - scoop n u x| ≤ 13 / (2:ℝ)^n := by
  have hm (i : ι) : 4^n ≤ N i := (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans (hn i)
  have h₁ := scoop_near hd hm (by positivity) (scoop_step hd hn ha hu) x
  have h₂ := scoop_near hd hn (by positivity) (scoop_step hd hm ha hu) x
  rw [abs_sub_comm,scoop_switch] at h₁
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [pow_succ (4:ℝ) n,pow_succ (2:ℝ) n,show (4:ℝ)^n = ((2:ℝ)^n)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num]
  field_simp
  ring_nf
  linarith [show 0 < ((2:ℝ)^n)^5 by positivity]

end Exciton.Boreas.Vortex
