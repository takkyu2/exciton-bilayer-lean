module

public import Exciton.VortCold

/-! Ternary labels, sign symmetry and the bound on the difference between any two labels. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {B k : ℕ} {D R Λ : ℝ} {A : ι → ℝ} {P : Packet N}
variable {b : Edges N} {u : Point N → ι → ℝ}


abbrev Label := Option Bool

def signed {E : Type} [Zero E] [Neg E] (v : E) : Label → E
  | none => 0
  | some true => v
  | some false => -v

def bias (a : ℝ) : Label → ℝ
  | none => 0
  | some _ => a

def swapSign : Equiv.Perm Label where
  toFun := Option.map Bool.not
  invFun := Option.map Bool.not
  left_inv := by rintro (_|a) <;> simp
  right_inv := by rintro (_|a) <;> simp

theorem signed_swap {E : Type} [AddCommGroup E] (v : E) (t : Label) :
    signed v (swapSign t) = -signed v t := by
  rcases t with _|(_|_) <;> simp [signed,swapSign]

theorem bias_swap (f : ℝ) (t : Label) : bias f (swapSign t) = bias f t := by
  rcases t with _|(_|_) <;> rfl

omit [∀ i, NeZero (N i)] [DecidableEq ι] in
theorem signed_held {p : Wind N} (h : Held o r p) (t : Label) : Held o r (signed p t) := by
  intro x hx k
  rcases t with _|(_|_) <;> simp [signed,h x hx k]
  change -col p k x = 0
  rw [h x hx k,neg_zero]

theorem signed_norm (p : Wind N) (t : Label) : ‖signed p t‖ ≤ ‖p‖ := by
  rcases t with _|(_|_) <;> simp [signed]

theorem signed_light {p : Wind N} (hk : 1000 ≤ k) (h : Held o (rad (110*k)) p)
    (hn : ‖p‖ ≤ 10000000*((2:ℝ)^k)^5) (s t : Label) :
    Light o (clock k) (limit k) (signed p s - signed p t) := by
  refine ⟨110*k,8*k,by unfold clock; omega,?_,?_⟩
  · intro x hx a
    rw [col_sub,signed_held h s x hx a,signed_held h t x hx a,sub_zero]
  have ha := (norm_sub_le (signed p s) (signed p t)).trans
    (add_le_add (signed_norm _ s) (signed_norm _ t))
  linarith only [ha,hn,allowance hk]

theorem Good.choice (h : Good B n D R P) (hd : 2 ≤ Fintype.card ι) (ha : Coeff A)
    (hc : Cold B D R Λ) (hr : P.ready B n) (hq : Cycle P.val.1)
    (hw : regular N) (hs : n < lastStage N) :
    ∃ (o : Point N) (b : Edges N), o ∈ P.sites ∧ represents P.val.1 b ∧
      ∀ s t, Light o (clock (generation n)) (limit (generation n))
        (signed (lift A Λ b P.val.2) s - signed (lift A Λ b P.val.2) t) := by
  obtain ⟨o,ho⟩ := (h.history.account ha.dim hc.start).nonempty
  obtain ⟨b,hb,hz,ht⟩ := h.small hd ha.dim hc.late hr ho hq hw hs
  exact ⟨o,b,ho,hb,signed_light (time_room (hc.late.trans hr.1.1))
    (h.held ha hc.late hr ho hz _) (h.norm_lift ha hc hr ht)⟩

end Exciton.Boreas.Vortex
