module

public import Exciton.Collision

/-! An arbitrary nonempty word improves the a priori bound by a factor of at least two. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B : Op I} {n m : ℕ} {s t β M : ℝ} {x : I}

theorem opposite (hg : Gap K) (hm : Envelope K β M) (hβ : 2000 ≤ β)
    (ha : Clean K x n s A) (hb : Word K m t B) (he : s+t = β) :
    ‖(A * bit x true * (B * bit x false)).trace‖ ≤ M * 2^(n+m+1) := by
  have hp : 0 ≤ M * 2^(n+m+1) := mul_nonneg hm.1 (by positivity)
  by_cases hs : 1000 ≤ s
  · have h := slide_far hg.1 hm ha (hb.right x false) he hs
    rw [← Nat.add_assoc] at h
    linarith
  rcases hb.last (fun y _ => y ≠ x) with hc|⟨i,j,u,v,X,Y,y,p,rfl,rfl,rfl,hx,hy,hp'⟩
  · apply cross_one hg.1 hm ha hb he
    have h := slide_far hg.1 hm hc (ha.word.left x false) ((add_comm ..).trans he) (by linarith)
    rw [← Matrix.mul_assoc,← Nat.add_assoc,Nat.add_comm m n,pow_succ] at h
    linarith
  have hh : y = x := not_not.mp hp'
  subst y
  cases p
  · have h := twin_down hg hm hy (ha.word.right x true |>.mul hx) (by linarith)
    rw [show A * bit x true * (X * bit x false * Y * bit x false) =
      (A * bit x true * X * bit x false) * (Y * bit x false) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    rw [show j+(n+1+i)+1 = n+(i+1+j)+1 by omega] at h
    simp only [Matrix.mul_assoc] at h ⊢
    linarith
  apply cross_one hg.1 hm ha hb he
  have h := twin_up hg.1 hm hy ((ha.word.left x false).mul hx) (by linarith)
  rw [show j+(n+1+i)+1 = n+(i+1+j)+1 by omega,pow_succ] at h
  rw [show X * bit x true * Y * bit x true * bit x false * A =
    (X * bit x true) * (Y * bit x true * (bit x false * A)) by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc] at h ⊢
  rw [pow_succ] at hp
  linarith

theorem final_creator (hg : Gap K) (hm : Envelope K β M) (hβ : 2000 ≤ β)
    (ha : Word K n β A) (x : I) :
    ‖(A * bit x true).trace‖ ≤ M * 2^n := by
  have hp : 0 ≤ M * 2^n := mul_nonneg hm.1 (by positivity)
  rcases ha.last (fun y _ => y ≠ x) with hc|⟨i,j,u,v,X,Y,y,p,rfl,rfl,rfl,hx,hy,hp'⟩
  · have h := slide_far hg.1 hm hc Run.unit (add_zero _) (by linarith)
    rw [Matrix.mul_one,Nat.add_zero] at h
    linarith
  have hh : y = x := not_not.mp hp'
  subst y
  rw [Matrix.mul_assoc,trace_mul_comm,show i+1+j = j+i+1 by omega]
  cases p
  · exact opposite hg hm hβ hy hx (add_comm ..)
  rw [← Matrix.mul_assoc]
  have h := twin_up hg.1 hm hy hx (add_comm ..)
  rw [show i+1+j = j+i+1 by omega] at hp
  linarith

theorem any_last (hg : Gap K) (hm : Envelope K β M) (hβ : 2000 ≤ β)
    (ha : Word K n β A) (x : I) (p : Bool) :
    ‖(A * bit x p).trace‖ ≤ M * 2^n := by
  cases p
  · rw [← trace_transpose,transpose_mul,bit_transpose,Bool.not_false,trace_mul_comm]
    exact final_creator hg.turn hm.turn hβ ha.turn x
  exact final_creator hg hm hβ ha x

theorem improve (hg : Gap K) (hm : Envelope K β M) (hβ : 2000 ≤ β) :
    Envelope K β (max ‖(exp (β • K)).trace‖ (M/2)) := by
  refine ⟨le_max_of_le_left (norm_nonneg _),fun n A ha => ?_⟩
  rcases ha.first (fun _ _ => False) with hf|⟨i,j,u,v,X,Y,x,p,rfl,rfl,rfl,hx,hy,_⟩
  · rw [hf.free.1,hf.free.2,pow_zero,mul_one]
    exact le_max_left ..
  rw [trace_mul_cycle]
  have h := any_last hg hm hβ ((hy.mul hx.word).congr rfl (add_comm ..) rfl) x p
  refine h.trans ?_
  rw [show i+1+j = j+i+1 by omega,pow_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  exact le_of_eq (by ring)

end Exciton.Cold
