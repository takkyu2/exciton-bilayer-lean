module

public import Exciton.SpireSaddle

/-! Real parts of holomorphic functions on the source disk. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

variable {F G : ℂ → ℝ}

def DiscReal (F : ℂ → ℝ) :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 2) ∧ ∀ z ∈ ball (0:ℂ) 2, (f z).re = F z

theorem DiscReal.sub (hf : DiscReal F) (hg : DiscReal G) :
    DiscReal (fun z => F z - G z) := by
  obtain ⟨f,hf,h₁⟩ := hf
  obtain ⟨g,hg,h₂⟩ := hg
  exact ⟨fun z => f z-g z,hf.sub hg,fun z hz => by rw [Complex.sub_re,h₁ z hz,h₂ z hz]⟩

theorem disc_height (hd : Differentiable ℂ f) (hn : ∀ z, ‖z‖ ≤ 2 → f z ≠ 0) :
    DiscReal (height f) := by
  have hp := hn 0 (by simp)
  have hi (z) (hz : z ∈ ball (0:ℂ) 2) := hn z (mem_ball_zero_iff.mp hz).le
  obtain ⟨L,_,hL,he⟩ := log_disk (by norm_num : (0:ℝ) < 2)
    (hd.differentiableOn.div_const (f 0)) (fun z hz => div_ne_zero (hi z hz) hp) (div_self hp)
  refine ⟨fun z => L z + (height f 0:ℂ),hL.add_const _,fun z hz => ?_⟩
  rw [Complex.add_re,Complex.ofReal_re,← Real.log_exp (L z).re,← Complex.norm_exp,he z hz,
    norm_div,Real.log_div (norm_ne_zero_iff.mpr (hi z hz)) (norm_ne_zero_iff.mpr hp)]
  exact sub_add_cancel _ _

theorem Shape.real_disk (hf : Shape f M δ R) : DiscReal (height f) :=
  disc_height hf.smooth (fun _ hz => hf.nonzero hz)

theorem Shape.level_disk (hf : Shape f M δ R) : DiscReal (level M f) := by
  apply hf.real_disk.sub
  exact disc_height (by unfold gauss; fun_prop) (fun _ _ => Complex.exp_ne_zero _)

theorem DiscReal.normalize (hf : DiscReal F) (hx : |x| ≤ 1/4) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 (3/2)) ∧ f 0 = 0 ∧
      ∀ z ∈ ball (0:ℂ) (3/2), (f z).re = F (x+z) - F x := by
  obtain ⟨g,hd,he⟩ := hf
  have ha : (x:ℂ) ∈ ball (0:ℂ) 2 := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]; linarith
  have hh : MapsTo (fun z : ℂ => (x:ℂ)+z) (ball 0 (3/2)) (ball 0 2) := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    apply (norm_add_le ..).trans_lt
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [mem_ball_zero_iff.mp hz]
  refine ⟨fun z => g (x+z) - g x,(hd.comp (by fun_prop) hh).sub_const _,by simp,fun z hz => ?_⟩
  rw [Complex.sub_re,he _ (hh hz),he _ ha]


end Glide

end Exciton
