module

public import Exciton.BoundaryDrop

/-! Contraction by the first collision with a finite on-site lowering operator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D P F H R : Op I} {n m k : ℕ} {s t u M : ℝ} {x y z : I} {p : Bool}
    {f : Op I →ₗ[ℂ] ℂ} {S : I → Prop}

def Interior (K : Op I) (S : I → Prop) (f : Op I →ₗ[ℂ] ℂ) (M : ℝ) (A : Op I) :=
  ∀ ⦃k m : ℕ⦄ ⦃u t : ℝ⦄ ⦃P B : Op I⦄, Bypass K S k u P → Word K m t B →
    ‖f (P*A*B)‖ ≤ M * 2^(k+m) * (5/4)

variable {𝓓 : Op I → Prop}

structure Vacua (K : Op I) (S : I → Prop) (𝓓 : Op I → Prop) (H : Op I) : Prop where
  down : ∀ F, 𝓓 F → Drops K S F
  hit : ∀ F, 𝓓 F → ∀ x, S x → ∀ p, F * bit x p = 0 ∨ F * bit x p = H ∨
    𝓓 (F * bit x p) ∨ 𝓓 (-(F * bit x p))
  vacant : ∀ f M, Deep K f M → Ends K f → Interior K S f M H

theorem Vacua.bound (v : Vacua K S 𝓓 H) (hm : Deep K f M) (he : Ends K f)
    (hF : 𝓓 F) : Interior K S f M F := by
  intro k m u t P B hp hb
  induction m using Nat.strong_induction_on generalizing F k u t P B with
  | ind m ih =>
    rcases hb.first (fun y _ => ¬ S y) with hb'|⟨n,l,s,r,A,Y,x,p,rfl,rfl,rfl,ha,hy,hx⟩
    · have hq := (v.down _ hF).right hm he hb' hp.word
      rw [pow_add]
      have hnn := mul_nonneg hm.1 (show (0:ℝ) ≤ 2^m*2^k by positivity)
      linarith only [hq,hnn]
    simp only [not_not] at hx
    have ht := (v.down _ hF).pass hm hp.word ha (hy.left x p)
    have hn : 0 ≤ M * 2^(k+n+l) := mul_nonneg hm.1 (by positivity)
    have hs : ‖f (P*A*(F*bit x p)*Y)‖ ≤ M * 2^(k+n+l) * (5/4) := by
      rcases v.hit _ hF x hx p with hz|hh|hd|hd
      · rw [hz,mul_zero,zero_mul,map_zero,norm_zero]
        positivity
      · rw [hh]
        exact v.vacant _ _ hm he (hp.mul ha) hy
      · exact ih l (by omega) hd (hp.mul ha) hy
      have hs := ih l (by omega) hd (hp.mul ha) hy
      rwa [Matrix.mul_neg,Matrix.neg_mul,map_neg,norm_neg] at hs
    simp only [Matrix.mul_assoc] at ht hs ⊢
    simp only [pow_add,pow_one] at hn ht hs ⊢
    linarith only [hn,ht,hs]

def Covered (K : Op I) (x : I) :=
  ∀ f M, Deep K f M → Ends K f → ∀ p, ∀ ⦃k m : ℕ⦄ ⦃u t : ℝ⦄ ⦃P B : Op I⦄,
    Run K (fun _ _ => False) k u P → Word K m t B →
    ‖f (P*bit x p*B)‖ ≤ M * 2^(k+m) * (3/2)

def Protected (K : Op I) := ∀ a : ℝ, ∀ x, Covered (K+a • 1) x

theorem Deep.recover (hm : Deep K f M) (he : Ends K f) (hc : ∀ x, Covered K x) :
    Deep K f (M*(3/4)) := by
  refine ⟨mul_nonneg hm.1 (by norm_num),fun n s A ha => ?_⟩
  rcases ha.first (fun _ _ => False) with h|⟨k,m,u,t,P,B,x,p,rfl,rfl,rfl,hp,hb,_⟩
  · rw [h.free.2,he.1,norm_zero]
    have := hm.1
    positivity
  have ht := hc x f M hm he p hp hb
  rw [show k+1+m = k+m+1 by omega,pow_succ]
  linarith only [ht]

end Exciton.Cold
