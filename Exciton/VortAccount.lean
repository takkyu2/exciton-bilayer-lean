module

public import Exciton.VortSplit

/-! One estimate for every local primitive of a surviving group, irrespective of the signs chosen later. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {b : ι → Point N → ℝ} {q : Faces N}

variable {p : Faces N} {B k k' l' t' m' : ℕ}

structure Account (B n : ℕ) (X : Finset (Point N)) (q : Faces N) (m t l k : ℕ) : Prop where
  nonempty : X.Nonempty
  support : onSites q X
  mass : 1 ≤ m
  time : t ≤ n
  route : tour X l
  length : lengthBound m t l
  bound : ∀ b, realizes b q (collar X (scale n)) →
    bill n t l k ≤ credit B n m + 968 * cost b (collar X (scale n))

theorem Account.start (B : ℕ) (x : Point N) (hs : onSites q {x}) (hm : 1 ≤ m) :
    Account B 0 {x} q m 0 0 0 := by
  refine ⟨singleton_nonempty x,hs,hm,le_rfl,.one _,?_,fun b _ => ?_⟩
  · rw [lengthBound,zero_add]
    exact Nat.le_mul_of_pos_left _ hm
  exact (bill_one B hm).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (cost_nn ..)))

theorem Account.neg (h : Account B n X q m t l k) :
    Account B n X (-q) m t l k := by
  refine ⟨h.nonempty,h.support.neg,h.mass,h.time,h.route,h.length,fun b he => ?_⟩
  have hu := he.neg
  rw [neg_neg] at hu
  simpa only [cost_neg] using h.bound _ hu

theorem Account.join (h : Account B n X q m t l k) (g : Account B n Y p m' t' l' k')
    (hd : apart X Y (3*(scale n-1))) (hm : meet X Y (256*scale n)) :
    Account B n (X ∪ Y) (q+p) (m+m') n (l+l'+512*scale n) (k+k'+1) := by
  have hc := hd.collars (r:=scale n) (by omega)
  refine ⟨h.nonempty.mono subset_union_left,h.support.add g.support,
    h.mass.trans (Nat.le_add_right _ _),le_rfl,?_,h.length.join g.length h.time g.time,?_⟩
  · rw [show 512*scale n = 2*(256*scale n) by omega]
    exact h.route.join g.route hd.disjoint hm
  intro b he
  obtain ⟨h₁,h₂⟩ := he.split h.support g.support hc
  rw [credit_add,join_cost b hc]
  exact (bill_join ..).trans (by linarith only [h.bound _ h₁,g.bound _ h₂])

theorem Account.advance (h : Account B n X q m t l k) (hd : Fintype.card ι ≤ 3)
    (hb : 32 ≤ B) (hz : sparse Z (scale n)) (hc : closeTo Z X (scale n))
    (hg : due B n t m → ¬ neutral q) :
    Account B (n+1) X q m t l (k+Z.card) := by
  refine ⟨h.nonempty,h.support,h.mass,h.time.trans (Nat.le_succ _),h.route,h.length,?_⟩
  intro b he
  have hi := collar_mono X (scale_le (Nat.le_succ n))
  apply bill_next h.mass (h.route.neighbours hz (scale_pos _) hd hc)
    (h.bound _ (he.mono hi)) (cost_mono _ hi)
  intro hf
  obtain ⟨o,ho⟩ := h.nonempty
  rw [scale_succ] at he ⊢
  exact ring_gain (scale_pos _) ho (fun x hx => mem_ball.mpr
    ((h.route.diam ho hx).trans (h.length.fits hf hb))) he h.support (hg hf)

theorem Account.estimate (h : Account B n X q m t l k) (he : realizes b q univ) :
    (k:ℝ) / 1027^3 + n + 1026 ≤ m * (1028 + 2*(B:ℝ)) + 968 * ∑ x, strength b x := by
  have hu := h.bound b (he.mono (subset_univ _))
  exact (bill_min ..).trans (hu.trans (add_le_add (credit_le ..)
    (mul_le_mul_of_nonneg_left (cost_mono b (subset_univ _)) (by norm_num))))

end Exciton.Boreas.Vortex
