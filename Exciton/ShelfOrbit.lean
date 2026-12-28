module

public import Exciton.FlintActivity

/-! A finite collection of bounded translated differences cannot carry a strictly positive constant. -/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Exciton.Knots
set_option backward.isDefEq.respectTransparency false

open Expansion Census
variable {I V : Type} [DecidableEq I]

variable [AddCommGroup V] {J : Finset I} {C x y : ℝ} {s : I → V} {G : ℕ → I → V → ℝ}

theorem orbit_sum (f : V → ℝ) (v w : V) (m : ℕ) :
    ∑ k ∈ range m, (f (v+k • w+w)-f (v+k • w)) = f (v + m • w) - f v := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,succ_nsmul,← add_assoc]; ring

theorem bounded_orbit (hb : ∀ i ∈ J, ∀ t, ∀ᶠ n in atTop, |G n i t| ≤ C)
    (h : ∀ t, ∀ᶠ n in atTop, x ≤ ∑ i ∈ J, (G n i (t+s i)-G n i t)) :
    x ≤ 0 := by
  induction J using Finset.induction_on generalizing C G x with
  | empty =>
    obtain ⟨n,hn⟩ := (h 0).exists
    simpa using hn
  | @insert i J hi ih =>
    by_contra! hx
    obtain ⟨m,hm⟩ := exists_nat_gt (2*C/x)
    have h₀ := (div_lt_iff₀ hx).mp hm
    let F (n : ℕ) (j : I) (t : V) := ∑ k ∈ range m, G n j (t+k • s i)
    have hf (j) (hj : j ∈ J) (t) : ∀ᶠ n in atTop, |F n j t| ≤ m*C := by
      filter_upwards [(eventually_all_finset (range m)).mpr (fun k _ =>
        hb j (mem_insert_of_mem hj) (t+k • s i))] with n hn
      exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum hn).trans_eq (by simp))
    have ha (t : V) : ∀ᶠ n in atTop, m*x - 2*C ≤ ∑ j ∈ J, (F n j (t+s j)-F n j t) := by
      filter_upwards [(eventually_all_finset (range m)).mpr (fun k _ => h (t+k • s i)),
        hb i (mem_insert_self ..) t,hb i (mem_insert_self ..) (t+m • s i)] with n hn hn' hn''
      have he := sum_le_sum hn
      simp only [sum_const,card_range,nsmul_eq_mul,sum_insert hi,sum_add_distrib] at he
      rw [orbit_sum,sum_comm] at he
      have hg (j : I) : F n j (t+s j)-F n j t =
          ∑ k ∈ range m, (G n j (t+k • s i+s j)-G n j (t+k • s i)) := by
        simp only [F,← sum_sub_distrib,add_right_comm t (s j)]
      simp_rw [hg]
      linarith only [he,abs_le.mp hn',abs_le.mp hn'']
    exact (not_lt.mpr (ih hf ha)) (sub_pos.mpr h₀)

end Exciton.Knots
