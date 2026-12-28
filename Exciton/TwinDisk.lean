module

public import Exciton.TwinChange
public import Exciton.Schwarz

/-! Two heat kernels with independent changes of basis on a polydisc. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Ribbon

open Embed Cold Virtual Magnet Circuit Thermal Cascade
open scoped ComplexOrder MatrixOrder ComplexConjugate
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C H S : Mat I} {k n m : ℕ} {b c u v τ : ℝ}
variable {D X Y P R : Mat I} {t r a : ℝ}

open Expansion
variable {E : Type} [DecidableEq E] {J : Finset E}

theorem pair_exp [Nonempty I] (he : n = k+k) (hk : 0 < k)
    (ha : (exp (symmPart A)).trace.re ≤ b) (hb : (exp (symmPart B)).trace.re ≤ b)
    (hc : ‖C‖ ≤ Real.exp a) (hd : ‖D‖ ≤ Real.exp a) :
    ‖(exp ((1-dt n) • A) * C * exp (dt n • B) * D).trace‖ ≤ Real.exp (a+a)*b := by
  have h₀ (X : Mat I) (hx : ‖X‖ ≤ Real.exp a) : ‖Real.exp (-a) • X‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_neg]
    exact inv_mul_le_one_of_le₀ hx (Real.exp_pos _).le
  have hh := pair_trace he hk ha hb (h₀ C hc) (h₀ D hd)
  simp only [Matrix.mul_smul,Matrix.smul_mul,trace_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),← mul_assoc] at hh
  rw [← Real.exp_add,← neg_add,Real.exp_neg] at hh
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp hh

theorem twin_exp [Nonempty I] (he : n = k+k) (hk : 0 < k)
    (ha : (exp (symmPart A)).trace.re ≤ b) (hb : (exp (symmPart B)).trace.re ≤ b)
    (hc : ‖C‖ ≤ 1) (hd : ‖D‖ ≤ 1) (hs : ‖S‖ ≤ a) (hr : ‖R‖ ≤ a) :
    ‖(actBy S (exp ((1-dt n) • A)) * C * actBy R (exp (dt n • B)) * D).trace‖ ≤
      Real.exp (4*a)*b := by
  have h₀ (P Q V : Mat I) (hp : ‖P‖ ≤ a) (hq : ‖Q‖ ≤ a) (hv : ‖V‖ ≤ 1) :
      ‖exp (-P)*V*exp Q‖ ≤ Real.exp (a+a) := by
    rw [Real.exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ((exp_norm _).trans
        (Real.exp_le_exp.mpr (by rwa [norm_neg])))))
      ((exp_norm _).trans (Real.exp_le_exp.mpr hq)) (norm_nonneg _) (Real.exp_pos _).le)
  have hh := pair_exp he hk ha hb (h₀ S R C hs hr hc) (h₀ R S D hr hs hd)
  simp only [actBy,Matrix.mul_assoc]
  rw [trace_mul_comm (exp S),show 4*a = a+a+(a+a) by ring]
  simpa only [Matrix.mul_assoc] using hh

def DiscDiff (G : (E → ℂ) → Mat I) := ∀ (x : E → ℂ) (i : E),
  Differentiable ℂ fun z : ℂ => G (x + z • mask {i})

structure Disc (X : Finset E → Mat I) (P : Mat I) (J : Finset E) (r a b : ℝ) : Prop where
  path : ∃ G L : (E → ℂ) → Mat I, DiscDiff G ∧ DiscDiff L ∧
    (∀ I ⊆ J, ∀ s : ℝ, actBy (L (mask I)) (exp (s • G (mask I))) * P =
      exp (s • X I) * P) ∧
    (∀ z, (∀ i ∈ J, ‖z i‖ ≤ r) → (exp (symmPart (G z))).trace.re ≤ b ∧ ‖L z‖ ≤ a)


theorem disc_trace [Nonempty I] {X Y : Finset E → Mat I}
    (he : n = k+k) (hk : 0 < k)
    (hp : Cut P) (hc : ‖C‖ ≤ 1) (hd : ‖D‖ ≤ 1) (hr : 1 < r)
    (ha : Disc X P J r a b) (hb : Disc Y P J r a b) :
    ‖Expansion.mixed (fun S => twins (X S) (Y S) P C D (dt n)) J‖ ≤
      Real.exp (4*a)*b * (2/r)^J.card := by
  obtain ⟨G,L,hg,hl,h₀,h₂⟩ := ha.path
  obtain ⟨F,M,hj,hm,h₃,h₅⟩ := hb.path
  let f (z : E → ℂ) :=
    (actBy (L z) (exp ((1-dt n) • G z)) * P * C *
      (actBy (M z) (exp (dt n • F z)) * P) * D).trace
  have hf : Along f := fun x i =>
    (traceLinearMap I ℂ ℂ).toContinuousLinearMap.differentiable.comp
      (((((change_diff (hg x i) (hl x i) _).mul_const P).mul_const C).mul
        ((change_diff (hj x i) (hm x i) _).mul_const P)).mul_const D)
  have hh (z : E → ℂ) (hz : ∀ i ∈ J, ‖z i‖ ≤ r) : ‖f z‖ ≤ Real.exp (4*a)*b := by
    have hh := twin_exp he hk (h₂ z hz).1 (h₅ z hz).1
      ((norm_mul_le P C).trans ((mul_le_of_le_one_left (norm_nonneg _) hp.norm_le).trans hc))
      ((norm_mul_le P D).trans ((mul_le_of_le_one_left (norm_nonneg _) hp.norm_le).trans hd))
      (h₂ z hz).2 (h₅ z hz).2
    simpa only [f,Matrix.mul_assoc] using hh
  have hi := mixed_disk hf hr J 0 (by simp) (fun z hz _ => hh z hz)
  have heq := mixed_congr (I:=J)
    (f:=fun S => f (mask S + 0)) (g:=fun S => twins (X S) (Y S) P C D (dt n))
    (fun S hs => by simp only [add_zero,f,h₀ S hs,h₃ S hs,twins])
  rwa [heq] at hi

end Ribbon

end Exciton
