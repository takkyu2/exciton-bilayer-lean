module

public import Exciton.Bounds

/-! Imaginary time words with arbitrary nonnegative spacings, including coincident fields.
The predicate on the alphabet is used to cut a word just before a collision. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

abbrev Op (I : Type) := Mat (Finset I)
variable {I : Type} [Fintype I] [DecidableEq I]

inductive Run (K : Op I) (P : I → Bool → Prop) : ℕ → ℝ → Op I → Prop
  | delay (s : ℝ) (hs : 0 ≤ s) : Run K P 0 s (exp (s • K))
  | leaf (x : I) (p : Bool) (h : P x p) : Run K P 1 0 (bit x p)
  | mul {n m s t A B} : Run K P n s A → Run K P m t B → Run K P (n+m) (s+t) (A*B)

abbrev Word (K : Op I) := Run K (fun _ _ => True)
abbrev Clean (K : Op I) (x : I) := Run K (fun y _ => y ≠ x)

variable {K A B : Op I} {P T : I → Bool → Prop} {n m : ℕ} {s t : ℝ} {x : I}

theorem Run.unit : Run K P 0 0 1 := by
  simpa only [zero_smul,exp_zero] using Run.delay (P := P) (K := K) 0 le_rfl

theorem letter (x : I) (p : Bool) : Word K 1 0 (bit x p) := Run.leaf x p trivial

theorem Run.nonneg (h : Run K P n s A) : 0 ≤ s := by
  induction h with
  | delay _ hs => exact hs
  | leaf => exact le_rfl
  | mul _ _ ih ik => exact add_nonneg ih ik

theorem Run.mono (h : Run K P n s A) (ht : ∀ x p, P x p → T x p) : Run K T n s A := by
  induction h with
  | delay _ hs => exact .delay _ hs
  | leaf x p hx => exact .leaf x p (ht x p hx)
  | mul _ _ ih ik => exact ih.mul ik

theorem Run.word (h : Run K P n s A) : Word K n s A := h.mono fun _ _ _ => trivial

theorem Run.congr (h : Run K P n s A) (hn : n = m) (hs : s = t) (he : A = B) :
    Run K P m t B := by rwa [← hn,← hs,← he]

theorem Run.left (h : Word K n s A) (x : I) (p : Bool) :
    Word K (n+1) s (bit x p * A) :=
  ((letter ..).mul h).congr (Nat.add_comm ..) (zero_add _) rfl

theorem Run.right (h : Word K n s A) (x : I) (p : Bool) :
    Word K (n+1) s (A * bit x p) :=
  (h.mul (letter ..)).congr rfl (add_zero _) rfl

theorem Run.first (h : Run K P n s A) (T : I → Bool → Prop) :
    Run K T n s A ∨ ∃ k l u v X Y x p, n = k+1+l ∧ s = u+v ∧ A = X * bit x p * Y ∧
      Run K T k u X ∧ Run K P l v Y ∧ ¬T x p := by
  induction h with
  | delay _ hs => exact .inl (.delay _ hs)
  | leaf x p hx =>
    by_cases h : T x p
    · exact .inl (.leaf _ _ h)
    exact .inr ⟨0,0,0,0,1,1,x,p,rfl,by simp,by simp,.unit,.unit,h⟩
  | @mul i j a b C D h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with h|⟨k,l,u,v,X,Y,x,p,rfl,rfl,rfl,hx,hy,ht⟩
    · rcases ih₂ with h'|⟨k,l,u,v,X,Y,x,p,rfl,rfl,rfl,hx,hy,ht⟩
      · exact .inl (h.mul h')
      exact .inr ⟨_,_,_,_,_,_,x,p,by omega,by rw [add_assoc],by simp only [Matrix.mul_assoc],
        h.mul hx,hy,ht⟩
    exact .inr ⟨_,_,_,_,_,_,x,p,by omega,by rw [add_assoc],by simp only [Matrix.mul_assoc],
      hx,hy.mul h₂,ht⟩

theorem Run.last (h : Run K P n s A) (T : I → Bool → Prop) :
    Run K T n s A ∨ ∃ k l u v X Y x p, n = k+1+l ∧ s = u+v ∧ A = X * bit x p * Y ∧
      Run K P k u X ∧ Run K T l v Y ∧ ¬T x p := by
  induction h with
  | delay _ hs => exact .inl (.delay _ hs)
  | leaf x p hx =>
    by_cases h : T x p
    · exact .inl (.leaf _ _ h)
    exact .inr ⟨0,0,0,0,1,1,x,p,rfl,by simp,by simp,.unit,.unit,h⟩
  | @mul i j a b C D h₁ h₂ ih₁ ih₂ =>
    rcases ih₂ with h|⟨k,l,u,v,X,Y,x,p,rfl,rfl,rfl,hx,hy,ht⟩
    · rcases ih₁ with h'|⟨k,l,u,v,X,Y,x,p,rfl,rfl,rfl,hx,hy,ht⟩
      · exact .inl (h'.mul h)
      exact .inr ⟨_,_,_,_,_,_,x,p,by omega,by rw [add_assoc],by simp only [Matrix.mul_assoc],
        hx,hy.mul h,ht⟩
    exact .inr ⟨_,_,_,_,_,_,x,p,by omega,by rw [add_assoc],by simp only [Matrix.mul_assoc],
      h₁.mul hx,hy,ht⟩

theorem Run.free (h : Run K (fun _ _ => False) n s A) : n = 0 ∧ A = exp (s • K) := by
  induction h with
  | delay => exact ⟨rfl,rfl⟩
  | leaf _ _ hx => contradiction
  | mul _ _ ih ik =>
    rw [ih.1,ik.1,ih.2,ik.2,add_smul,Matrix.exp_add_of_commute _ _
      (((Commute.refl K).smul_left _).smul_right _)]
    exact ⟨rfl,rfl⟩

end Exciton.Cold
