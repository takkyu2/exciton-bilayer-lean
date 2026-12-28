module

public import Exciton.CargoProduct
public import Exciton.ProductLimit

/-! An arbitrary bounded correction can stay in the generator during the ordered evolution. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Filter Topology Passage
open scoped Kronecker
variable {T ι Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    {j : Z → T} {d : ℕ} {H : ι → Mat (Fock Z)} {t p q u C : ℝ}
    {A B : ι → Mat (Fock Z × Y)}

def firstLeg (Y : Type) [Fintype Y] [DecidableEq Y] :
    Mat (Fock Z) →ₐ[ℂ] Mat (Fock Z × Y) where
  toFun := innerCopy Y
  map_zero' := map_zero _
  map_one' := one_kronecker_one
  map_add' := map_add _
  map_mul' A B := by
    change (A*B) ⊗ₖ (1:Mat Y) = (A ⊗ₖ (1:Mat Y)) * (B ⊗ₖ (1:Mat Y))
    rw [← mul_kronecker_mul,Matrix.one_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul]
    rw [show innerCopy Y (1:Mat (Fock Z)) = 1 from one_kronecker_one]

open scoped Matrix.Norms.Operator in
theorem first_exp (Y : Type) [Fintype Y] [DecidableEq Y] (M : Mat (Fock Z)) :
    innerCopy Y (exp M) = exp (innerCopy Y M) :=
  map_exp (firstLeg Y) (firstLeg Y).toLinearMap.continuous_of_finiteDimensional M

namespace Dressed
variable [Nonempty Y]

theorem free (ht : 0 ≤ t) :
    Dressed j d H t 1 (fun i => exp (t • innerCopy Y (H i))) := by
  have hh : admissible j d [(t,(1:Mat (Fock Z)),1)] := by
    intro a ha
    rw [List.mem_singleton] at ha
    subst a
    exact ⟨ht,Or.inl ⟨rfl,le_rfl⟩⟩
  have he : history H [(t,1,1)] (1:Mat Y) = fun i => exp (t • innerCopy Y (H i)) := by
    funext i
    rw [history,Passage.cons,Passage.nil,Matrix.one_mul,Matrix.mul_one,
      ← (innerCopy Y).map_smul_of_tower,← first_exp]
    rfl
  have hm := word (H:=H) hh (1:Mat Y)
  rw [he] at hm
  simpa only [invoice,elapsed,List.map_nil,List.map_cons,List.prod_cons,List.prod_nil,
    List.sum_cons,List.sum_nil,add_zero,mul_one,norm_one] using hm

open scoped Matrix.Norms.Operator in
theorem heat [Fintype ι] {L : Mat (Fock Z × Y)} (h : Dressed j d H 0 p (fun _ => L))
    (ht : 0 ≤ t) : Dressed j d H t (Real.exp (t*p))
      (fun i => exp (t • (innerCopy Y (H i) + L))) := by
  let f (i : ι) (u : ℝ) := (1 + u • (t • L)) * exp (u • (t • innerCopy Y (H i)))
  have hd (i : ι) : HasDerivAt (f i) (t • (innerCopy Y (H i) + L)) 0 := by
    have hx : HasDerivAt (fun u : ℝ => 1 + u • (t • L)) (t • L) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (t • L)).const_add (1:Mat (Fock Z × Y))
    simpa [f,smul_add,add_comm] using! hx.fun_mul (hasDerivAt_exp_smul_const (t • innerCopy Y (H i)) 0)
  refine closed (f:=fun n i => f i (dt n) ^ n) (tendsto_pi_nhds.mpr fun i =>
    product_limit (hd i) (by simp [f])) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hu : 0 ≤ dt n*t := by unfold dt; positivity
  have hb := (initial.add (h.real (dt n*t))).times (free (Y:=Y) hu)
  rw [zero_add,abs_of_nonneg hu,mul_one] at hb
  have hc := (hb.raise (q:=Real.exp (dt n*t*p)) (by rw [add_comm]; exact Real.add_one_le_exp _)).power n
  rw [← Real.exp_nat_mul] at hc
  simp only [← mul_assoc,dt,mul_inv_cancel₀ hn',one_mul] at hc
  simp only [f,smul_smul,dt]
  exact hc

end Dressed

end Embed.Layout

end Exciton
