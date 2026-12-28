module

public import Exciton.WordBounds

/-! Duhamel bound for moving a creation matrix through a positive length of imaginary time. The reference rate may be complex. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open intervalIntegral
variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B : Op I} {n : ℕ} {s t β M : ℝ} {x : I} {z : ℂ}

def defect (K A : Op I) (z : ℂ) := K * A - A * K + z • A

def tailFactor (z : ℂ) (t : ℝ) := Real.exp (-(t * z.re))

def transport (K A : Op I) (s : ℝ) (z : ℂ) (t : ℝ) :=
  Complex.exp (-(↑t * z)) • (exp ((s-t) • K) * A * exp (t • K))

theorem transport_deriv (K A : Op I) (s : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (transport K A s z) (-(transport K (defect K A z) s z t)) t := by
  have hr := (hasDerivAt_exp_smul_const K (s-t)).scomp t ((hasDerivAt_id' t).const_sub s)
  have hc : HasDerivAt (fun u : ℝ => Complex.exp (-(↑u * z)))
      (Complex.exp (-(↑t * z)) * (-z)) t := by
    simpa using! (((hasDerivAt_id' (t:ℂ)).mul_const z).neg.cexp.comp_ofReal (z := t))
  have hd := hc.smul ((hr.mul_const A).fun_mul (hasDerivAt_exp_smul_const' K t))
  unfold transport defect
  convert hd using 1 <;> try rfl
  simp only [Function.comp_apply,neg_smul,one_smul,Matrix.neg_mul,
    Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_assoc,smul_add,smul_sub,smul_neg,smul_smul,mul_neg]
  abel

theorem transport_cost (K : Op I) (s : ℝ) (z : ℂ) (ht : t ∈ Set.Icc (0:ℝ) s)
    {a : ℝ} (hA : Cost K 0 A a) :
    Cost K s (transport K A s z t) (tailFactor z t * a) := by
  have h := (((Cost.delay K (sub_nonneg.mpr ht.2)).mul hA).mul
    (Cost.delay K ht.1)).smul (Complex.exp (-(↑t * z)))
  simpa only [transport,tailFactor,add_zero,sub_add_cancel,one_mul,mul_one,
    Complex.norm_exp,Complex.neg_re,Complex.re_ofReal_mul] using h

theorem scalar_decay (z : ℂ) (t : ℝ) :
    HasDerivAt (fun x => -tailFactor z x) (tailFactor z t * z.re) t := by
  simpa only [tailFactor,one_mul,mul_neg,neg_neg,Pi.neg_apply] using!
    (((hasDerivAt_id' t).mul_const z.re).neg.exp.neg)

theorem dissipate (K A : Op I) (hs : 0 ≤ s) (hz : 0 < z.re)
    (hd : Cost K 0 (defect K A z) (z.re/16)) :
    Cost K s (exp (s • K) * A - Complex.exp (-(↑s * z)) • (A * exp (s • K)))
      ((1 - tailFactor z s) / 16) := by
  have hp : tailFactor z s ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hz.le))
  refine ⟨div_nonneg (sub_nonneg.mpr hp) (by norm_num),?_⟩
  intro f C hc hf
  let F := (f.restrictScalars ℝ).toContinuousLinearMap
  let g t := F (transport K (defect K A z) s z t)
  have hg : Continuous g := by
    unfold g transport
    fun_prop
  have he : (∫ t : ℝ in 0..s, g t) =
      f (exp (s • K) * A - Complex.exp (-(↑s * z)) • (A * exp (s • K))) := by
    have he := integral_eq_sub_of_hasDerivAt
      (a := 0) (b := s)
      (f := fun t => -(F (transport K A s z t))) (f' := g)
      (fun t _ => by
        have h := (F.hasFDerivAt.comp_hasDerivAt t (transport_deriv K A s z t)).neg
        simpa only [map_neg,neg_neg] using! h)
      (hg.intervalIntegrable ..)
    rw [he,map_sub,neg_sub_neg]
    change f (transport K A s z 0) - f (transport K A s z s) = _
    simp [transport]
  rw [← he]
  apply (norm_integral_le_integral_norm hs).trans
  let m t := tailFactor z t * z.re
  have hm : Continuous m := by unfold m tailFactor; fun_prop
  have hb : (∫ t : ℝ in 0..s, m t) = 1 - tailFactor z s := by
    simpa [m,tailFactor,sub_eq_add_neg,add_comm] using integral_eq_sub_of_hasDerivAt
      (a := 0) (b := s) (fun t _ => scalar_decay z t) (hm.intervalIntegrable ..)
  calc
    _ ≤ ∫ t : ℝ in 0..s, C / 16 * m t := by
      refine integral_mono_on hs (hg.norm.intervalIntegrable ..)
        ((continuous_const.mul hm).intervalIntegrable ..) ?_
      intro t ht
      refine ((transport_cost K s z ht hd).2 f C hc hf).trans_eq ?_
      unfold m
      ring
    _ = _ := by rw [integral_const_mul,hb]; ring

theorem tail_mul (z : ℂ) (s t : ℝ) :
    tailFactor z (s+t) = tailFactor z s * tailFactor z t := by
  rw [tailFactor,tailFactor,tailFactor,add_mul,neg_add,Real.exp_add]

theorem tail_le (hs : 0 ≤ s) (hz : 0 < z.re) : tailFactor z s ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hz.le))

theorem tail_pos (z : ℂ) (s : ℝ) : 0 < tailFactor z s := Real.exp_pos _

end Exciton.Cold
