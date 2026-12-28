module

public import Exciton.VortClassical

/-! The pinned Gaussian integral is finite and the winding series converges at every background. -/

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

structure GaussianDomain (A : ι → ℝ) (N : ι → ℕ) [∀ i, NeZero (N i)] (Λ : ℝ) : Prop where
  pos : ∀ p, 0 < anchored A Λ (shell (0 : Wind N → ℝ)) p
  converges : ∀ p, Summable (fun k => anchored A Λ (shell (0 : Wind N → ℝ)) (p+winding A N Λ k))

theorem constant_mild (N : ι → ℕ) [∀ i, NeZero (N i)] :
    MildField (0 : Wind N → ℝ) (1/64) := by
  have he : Rectangles (0 : Wind N → ℝ) (1/64) := by
    intro u _ x a b s t
    simp only [corner,Pi.zero_apply,sub_self,abs_zero,chargeNorm]
    positivity
  exact he.mild contDiff_const (by norm_num)

theorem centered_gaussian (h : Patch A univ l₀) (ha : Coeff A) (hΛ : 0 < Λ) :
    ∃ d : ℝ, 0 < d ∧ ∃ u g H, Jet u g H (1/16) ∧
      (∀ p, d * anchored A Λ (shell (0 : Wind N → ℝ)) p = shell u (whole A N p)) ∧
      ∀ p, dot (whole A N p) (g 0) = 0 := by
  have hh := constant_mild N
  obtain ⟨_,d,hd,hd'⟩ := common_shell h ha hΛ hh le_rfl
  obtain ⟨_,_,hj,_⟩ := hh
  obtain ⟨_,h₁,g,H,hg,_⟩ := h.frame.resolve hj (by norm_num)
  rw [cap_whole h] at h₁
  norm_num at hg
  refine ⟨d,hd,_,g,H,hg,fun p => (hd' p).symm.trans (h₁ p),fun p => hg.still fun t => ?_⟩
  have ht := pool_flip l₀ (f:=shell (0 : Wind N → ℝ)) (fun p => by simp [shell]) (t • p)
  rw [h₁,h₁,map_neg,map_smul,shell,shell,norm_neg,Real.exp_eq_exp,sub_right_inj] at ht
  exact ht

theorem gaussian_domain (h : Patch A univ l₀) (ha : Coeff A) (hc : ColdEnough B D Λ)
    (hb : broad N) : GaussianDomain A N Λ := by
  obtain ⟨d,hd,u,g,H,hj,he,hg⟩ := centered_gaussian h ha hc.positive
  have hp (p : Wind N) : 0 < anchored A Λ (shell (0 : Wind N → ℝ)) p :=
    pos_of_mul_pos_right ((he p).symm ▸ shell_pos _ _) hd.le
  refine ⟨hp,fun p => ?_⟩
  let x := origin A Λ (whole A N p)
  choose k hk using (fun i => nearest (x i))
  have ht (v : ι → ℤ) : d * anchored A Λ (shell (0 : Wind N → ℝ)) (p+winding A N Λ v) ≤
      shell u 0 * Glaze.decay (v-k) := by
    rw [he]
    refine (hj.envelope le_rfl (hg _)).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ (exp_decay _)) (shell_pos _ _).le)
    rw [exp_le_exp]
    have h₁ := hc.rise ha hb p v
    have h₂ := Glaze.travel_sq x k v hk
    unfold x at h₂
    linarith only [h₁,h₂,sq_nonneg ‖whole A N (p + winding A N Λ v)‖]
  apply summable_of_sum_le (fun i => (hp _).le)
    (c:=shell u 0 * 4^Fintype.card ι / d)
  intro s
  rw [le_div_iff₀ hd,mul_comm,mul_sum]
  refine (sum_le_sum fun i _ => ht i).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (lattice_shift k s) (shell_pos _ _).le

end Exciton.Boreas.Vortex
