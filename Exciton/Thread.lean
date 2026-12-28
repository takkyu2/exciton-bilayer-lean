module

public import Exciton.Margins

/-! Interior collisions for open words. No cyclic shift is used. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D P : Op I} {n m k : ℕ} {s t u M : ℝ} {x : I} {f : Op I →ₗ[ℂ] ℂ}

theorem Deep.single (hm : Deep K f M) (hg : Low K) (he : Ends K f)
    (ha : Clean K x n s A) (hb : Word K m t B) :
    ‖f (A * bit x true * B)‖ ≤ M * 2^(n+m) * (3/4) := by
  have h := hm.slide hg Run.unit ha hb
  rw [Matrix.one_mul,Matrix.one_mul,Matrix.mul_assoc (bit x true),Nat.zero_add] at h
  have ht := hm.boundary hg he (ha.word.mul hb) x
  have hp : 0 ≤ M * 2^(n+m) := mul_nonneg hm.1 (by positivity)
  linarith

theorem Deep.twin (hm : Deep K f M) (hg : Low K)
    (hp : Word K k u P) (ha : Clean K x n s A) (hb : Word K m t B) :
    ‖f (P * bit x true * A * bit x true * B)‖ ≤ M * 2^(k+1+n+m) / 16 := by
  have h := hm.slide hg (hp.right x true) ha hb
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc P (bit x true) (bit x true),
    bit_square,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul,map_zero,norm_zero,add_zero] at h
  exact h

theorem Deep.twinDown (hm : Deep K f M) (hg : Gap K)
    (hp : Word K k u P) (ha : Clean K x n s A) (hb : Word K m t B) :
    ‖f (P * bit x false * A * bit x false * B)‖ ≤ M * 2^(k+1+n+m) / 16 := by
  have h := hm.turn.twin hg.2 hb.turn ha.turn hp.turn
  rw [show m+1+n+k = k+1+n+m by omega] at h
  simpa only [flip_apply,transpose_mul,transpose_transpose,bit_transpose,Bool.not_true,
    Matrix.mul_assoc] using h

theorem Deep.cross (hm : Deep K f M) (hg : Gap K)
    (hp : Word K k u P) (ha : Clean K x n s A) (hb : Word K m t B)
    (h' : ‖f (P * bit x true * (bit x false * A * B))‖ ≤ M * 2^(k+(n+1+m)) * (3/4)) :
    ‖f (P * bit x false * A * bit x true * B)‖ ≤ M * 2^(k+1+n+m) * (3/2) := by
  have h := hm.slide hg.1 (hp.right x false) ha hb
  have hx : bit x false * bit x true = 1 - bit x true * bit x false :=
    eq_sub_of_add_eq (bit_unit x false)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc P (bit x false) (bit x true),
    hx,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.sub_mul,map_sub,
    ← Matrix.mul_assoc P (bit x true),Matrix.mul_assoc (P * bit x true),
    Matrix.mul_assoc (P * bit x true)] at h
  have ht := norm_sub_le (f (P*A*B)) (f (P*bit x true*(bit x false*A*B)))
  have h₁ := hm.2 _ _ _ ((hp.mul ha.word).mul hb)
  rw [show k+(n+1+m) = k+n+m+1 by omega,pow_succ] at h'
  rw [show k+1+n+m = k+n+m+1 by omega,pow_succ] at h ⊢
  have hz : 0 ≤ M*2^(k+n+m) := mul_nonneg hm.1 (by positivity)
  linarith only [h,ht,h₁,h',hz]

theorem Deep.meet (hm : Deep K f M) (hg : Gap K) (he : Ends K f)
    (hp : Word K k u P) (ha : Clean K x n s A) (hb : Word K m t B) :
    ‖f (P * bit x false * A * bit x true * B)‖ ≤ M * 2^(k+1+n+m) * (3/2) := by
  rcases hp.last (fun y _ => y ≠ x) with hc|⟨i,j,r,l,X,Y,y,p,rfl,rfl,rfl,hx,hy,hp'⟩
  · exact hm.cross hg hp ha hb (hm.single hg.1 he hc ((ha.word.left _ _).mul hb))
  have hh : y = x := not_not.mp hp'
  subst y
  cases p
  · have h := hm.twinDown hg hx hy ((ha.word.right x true).mul hb)
    rw [show i+1+j+(n+1+m) = i+1+j+1+n+m by omega] at h
    simp only [Matrix.mul_assoc] at h ⊢
    linarith [norm_nonneg (f (X * (bit x false * (Y * (bit x false * (A * (bit x true * B)))))))]
  apply hm.cross hg hp ha hb
  have h := hm.twin hg.1 hx hy ((ha.word.left x false).mul hb)
  linarith [norm_nonneg (f (X * bit x true * Y * bit x true * (bit x false * A * B)))]

theorem Deep.anyUp (hm : Deep K f M) (hg : Gap K) (he : Ends K f)
    (ha : Word K n s A) (hb : Word K m t B) (x : I) :
    ‖f (A * bit x true * B)‖ ≤ M * 2^(n+1+m) * (3/4) := by
  rw [show n+1+m = n+m+1 by omega,pow_succ]
  rcases ha.last (fun y _ => y ≠ x) with hc|⟨i,j,r,l,X,Y,y,p,rfl,rfl,rfl,hx,hy,hp'⟩
  · have h := hm.single hg.1 he hc hb
    linarith [norm_nonneg (f (A * bit x true * B))]
  have hh : y = x := not_not.mp hp'
  subst y
  cases p
  · linarith [hm.meet hg he hx hy hb]
  linarith [hm.twin hg.1 hx hy hb,norm_nonneg (f (X*bit x true*Y*bit x true*B))]

theorem Deep.improve (hm : Deep K f M) (hg : Gap K) (he : Ends K f) :
    Deep K f (M * (3/4)) := by
  refine ⟨mul_nonneg hm.1 (by norm_num),fun n s A h => ?_⟩
  rcases h.first (fun _ _ => False) with hf|⟨i,j,u,v,X,Y,x,p,rfl,rfl,rfl,hx,hy,_⟩
  · rw [hf.free.2,he.empty,norm_zero]
    have := hm.1; positivity
  rw [mul_right_comm]
  cases p
  · have ht := hm.turn.anyUp hg.turn he.turn hy.turn hx.word.turn x
    rw [show j+1+i = i+1+j by omega] at ht
    simpa only [flip_apply,transpose_mul,transpose_transpose,bit_transpose,Bool.not_true,
      Matrix.mul_assoc] using ht
  exact hm.anyUp hg he hx.word hy x

end Exciton.Cold
