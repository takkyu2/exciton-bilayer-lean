module

public import Exciton.FloeMajor

/-! Positive comparison of pinned integrals with and without residual windings. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {I : Type} [Fintype I] {L : List (Packet N)}
    {v : I → Wind N} {b : I → ℝ}

def central (A : ι → ℝ) (Λ : ℝ) (v : I → Wind N) (b : I → ℝ)
    (f : Wind N → ℝ) (p : Wind N) :=
  ∑ i, exp (-b i) * anchored A Λ f (p+v i)

def combined (A : ι → ℝ) (Λ : ℝ) (L : List (Packet N)) (f : Wind N → ℝ) (p : Wind N) :=
  readout L (orbitTest A Λ f p) 0

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem readout_le {u z : Raw N → ℝ} (h : ∀ x, u x ≤ α * z x) (L : List (Packet N)) (x) :
    readout L u x ≤ α * readout L z x := by
  induction L generalizing x with
  | nil => exact h x
  | cons P L ih =>
    rw [readout,readout,triSum,triSum,mul_add α,mul_left_comm α,mul_add α]
    exact add_le_add (ih _) (mul_le_mul_of_nonneg_left (add_le_add (ih _) (ih _)) (exp_pos _).le)

variable (d : GaussianDomain A N Λ)
include d

theorem GaussianDomain.central_le (hf : Dominated f) (hg : Dominated g)
    (he : ∀ x, f x ≤ α * g x) (p : Wind N) :
    central A Λ v b f p ≤ α * central A Λ v b g p := by
  rw [central,central,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (d.anchor_le hf hg he _) (exp_pos _).le

theorem GaussianDomain.full_le (hf : Dominated f) (hg : Dominated g)
    (he : ∀ x, f x ≤ α * g x) (p : Wind N) :
    combined A Λ L f p ≤ α * combined A Λ L g p := by
  refine readout_le (fun x => ?_) L 0
  by_cases hx : legal x.1
  · simp only [orbitTest,hx,ite_true,orbital]
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun k => d.anchor_le hf hg he _) (d.wound hf _ _)
      ((d.wound hg _ _).mul_left α)
  simp [orbitTest,hx]

theorem GaussianDomain.central_pos [Nonempty I] (hf : Tame φ) (p : Wind N) :
    0 < central A Λ v b (shell φ) p := by
  refine sum_pos (fun i _ => mul_pos (exp_pos _) ?_) univ_nonempty
  obtain ⟨M,hM⟩ := hf.2
  have he (x) : shell (0 : Wind N → ℝ) x ≤ exp M * shell φ x := by
    rw [shell,shell,Pi.zero_apply,← exp_add,exp_le_exp]
    linarith only [(abs_le.mp (hM x)).2]
  have hz : Tame (0 : Wind N → ℝ) := ⟨continuous_const,0,by simp⟩
  exact pos_of_mul_pos_right ((d.pos _).trans_le (d.anchor_le hz.envelope hf.envelope he _))
    (exp_pos _).le

omit d in
theorem perturb_le (h : ∀ p, ψ p - φ p ≤ α) (p : Wind N) :
    shell φ p ≤ exp α * shell ψ p := by
  rw [shell,shell,← exp_add,exp_le_exp]
  linarith only [h p]

theorem GaussianDomain.log_bound [Nonempty I] (hf : Tame φ) (hg : Tame ψ)
    (h : ∀ p, |φ p - ψ p| ≤ α) (p : Wind N) :
    |log (central A Λ v b (shell φ) p) - log (central A Λ v b (shell ψ) p)| ≤ α := by
  have h₁ := d.central_pos (v:=v) (b:=b) hf p
  have h₂ := d.central_pos (v:=v) (b:=b) hg p
  have hu := d.central_le (v:=v) (b:=b) hf.envelope hg.envelope
    (perturb_le (α:=α) (fun x => by linarith only [(abs_le.mp (h x)).1])) p
  have hv := d.central_le (v:=v) (b:=b) hg.envelope hf.envelope
    (perturb_le (fun x => (abs_le.mp (h x)).2)) p
  have hu' := log_le_log h₁ hu
  have hv' := log_le_log h₂ hv
  rw [log_mul (exp_pos _).ne' h₂.ne',log_exp] at hu'
  rw [log_mul (exp_pos _).ne' h₁.ne',log_exp] at hv'
  rw [abs_le]; constructor <;> linarith only [hu',hv']

end Exciton.Boreas.Vortex
