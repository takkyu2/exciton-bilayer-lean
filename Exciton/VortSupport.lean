module

public import Exciton.VortPrimitive

/-! The seam correction stays within one lattice unit of the coordinate box. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {M : Type} [AddCommGroup M] {f g : Point N → M}
    {a : ι} {c : ZMod (N i)} {q : Faces N} {u : Lines N}


section
omit [Fintype ι]

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem boxed.plaq (h : boxed o r q) (i j : ι) : boxed o r (plaq q i j) := by
  intro x a hx
  rw [Vortex.plaq,h _ _ hx]
  rfl

theorem boxed.seam_loop (h : boxed o r f) (he : i ≠ j) :
    boxed o (r+1) (seamAt i (notch o r i) (arcSum j (notch o r j) (loopSum i f))) := by
  intro x a ha
  unfold seamAt
  split
  next hx =>
    have hi : a ≠ i := by
      rintro rfl
      exact ha.not_ge (notch_near hx)
    by_cases hj : a = j
    · subst a
      refine sum_eq_zero fun k hk => loop_apply_zero fun w => ?_
      apply h _ j
      rw [put_ne _ _ hi,put_same]
      exact outside_arc ha (mem_range.mp hk)
    refine arc_apply_zero fun v => loop_apply_zero fun w => ?_
    apply h _ a
    rw [put_ne _ _ hi,put_ne _ _ hj]
    omega
  rfl

theorem boxed.primitive (h : boxed o r q) (he : i ≠ j) (k : ι) :
    boxed o (r+1) (Vortex.primitive o r q i j k) := by
  by_cases hk : k = i
  · subst k
    intro x a ha
    simp only [Vortex.primitive,ite_true,gutter,Pi.neg_apply,(h.plaq i j).seam_loop he x a ha,neg_zero]
  rw [primitive_ne _ _ _ _ hk]
  exact (h.plaq i k).arc _

end

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem boxed.ball (h : boxed o r f) (hd : Fintype.card ι ≤ 3)
    (hx : 3*r < distance o x) : f x = 0 := by
  by_contra hf
  have ht : distance o x ≤ ∑ _ : ι, r :=
    sum_le_sum fun i _ => le_of_not_gt (fun h' => hf (h x i h'))
  simp only [sum_const,card_univ,smul_eq_mul] at ht
  exact hx.not_ge (ht.trans (Nat.mul_le_mul_right r hd))

omit [DecidableEq ι] in
theorem axes (h : 2 ≤ Fintype.card ι) : ∃ i j : ι, i ≠ j := by
  have := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card ι by omega)
  exact exists_pair_ne ι

omit [DecidableEq ι] in
theorem third (h : 3 ≤ Fintype.card ι) (i j : ι) : ∃ a : ι, a ≠ i ∧ a ≠ j := by
  classical
  by_contra! hn
  have ht : (univ : Finset ι) ⊆ {i,j} := fun k _ => by simp; tauto
  have he := (card_le_card ht).trans (card_insert_le ..)
  rw [card_univ,card_singleton] at he
  omega

theorem small_plane (hc : Cycle q) (hb : boxed o r q) (hf : fits N r)
    (hd : 3 ≤ Fintype.card ι) (he : i ≠ j) : loopSum j (loopSum i (plaq q i j)) = 0 := by
  obtain ⟨a,ha,hj⟩ := third hd i j
  exact hc.plane ha hj he _ (hb.cut hf a)

theorem compact_integer (hc : Cycle q) (hb : boxed o r q) (hf : fits N r)
    (hd : 2 ≤ Fintype.card ι) (hn : neutral q) :
    ∃ u : Lines N, curl u = q ∧ ∀ i, boxed o (r+1) (u i) := by
  obtain ⟨i,j,he⟩ := axes hd
  exact ⟨_,primitive_curl hc hb hf he (hn.loop he),hb.primitive he⟩

end Exciton.Boreas.Vortex
