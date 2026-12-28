module

public import Exciton.VortTwo

/-! Integrating a closed one-form with vanishing periods in any abelian group. -/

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

variable {b d : ι → Point N → M}


def closedLine (b : ι → Point N → M) := ∀ i j, diff i (b j) = diff j (b i)

def periods (b : ι → Point N → M) (i : ι) := loopSum i (b i) 0

def delta (f : Point N → M) (i : ι) := diff i f

section
omit [Fintype ι] [∀ i, NeZero (N i)]

theorem diff_add (i : ι) (f g : Point N → M) : diff i (f+g) = diff i f + diff i g := by
  funext x; simp only [diff,Pi.add_apply]; abel

theorem delta_add (f g : Point N → M) : delta (f+g) = delta f + delta g :=
  funext fun i => diff_add i f g

theorem delta_sub (f g : Point N → M) : delta (f-g) = delta f - delta g :=
  funext fun i => diff_sub i f g

theorem closedLine.sub (h : closedLine b) (h' : closedLine d) : closedLine (b-d) := by
  intro i j
  rw [Pi.sub_apply,Pi.sub_apply,diff_sub,diff_sub,h i j,h' i j]

theorem closed_delta (f : Point N → M) : closedLine (delta f) := fun i j => diff_comm i j f

theorem curl_zero (u : Lines N) : curl u = 0 ↔ closedLine u := by
  constructor
  · intro h i j
    apply sub_eq_zero.mp
    rw [← plaq_curl,h]; rfl
  intro h
  funext x i j
  exact congrFun (sub_eq_zero.mpr (h i j)) x

end

theorem diff_const (h : ∀ i, diff i f = 0) (x y : Point N) : f x = f y := by
  let z (S : Finset ι) : Point N := fun i => if i ∈ S then y i else x i
  have hz (S : Finset ι) : f x = f (z S) := by
    induction S using Finset.induction_on with
    | empty => simp [z]
    | @insert a S _ ih =>
      have he : z (insert a S) = put (z S) a (y a) := by
        funext k
        by_cases hk : k = a
        · subst k; simp [z]
        rw [put_ne _ _ hk]
        simp [z,hk]
      rw [he,ih]
      exact diff_total (h a) _ _
  simpa [z] using hz univ

theorem closedLine.loop (h : closedLine b) (i : ι) (x : Point N) :
    loopSum i (b i) x = periods b i := by
  refine diff_const (fun j => ?_) x 0
  by_cases he : j = i
  · subst j; exact loop_invariant ..
  rw [diff_loop he,h j i,loop_diff]

omit [Fintype ι] in
theorem periods_delta (f : Point N → M) : periods (delta f) = 0 := by
  ext i; simp [periods,delta,loop_diff]

omit [Fintype ι] in
theorem periods_sub (b d : ι → Point N → M) : periods (b-d) = periods b - periods d := by
  ext i; simp [periods,loop_sub]

theorem closedLine.integrate (h : closedLine b) (hp : periods b = 0) :
    ∃ f, delta f = b := by
  have hu (S : Finset ι) : ∃ f : Point N → M, ∀ i ∈ S, diff i f = b i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert a S ha ih =>
      obtain ⟨f,hf⟩ := ih
      let e := b a-diff a f
      have he : loopSum a e = 0 := by
        unfold e
        rw [loop_sub,loop_diff,sub_zero]
        funext x
        rw [h.loop,hp,Pi.zero_apply,Pi.zero_apply]
      refine ⟨f+arcSum a 0 e,fun i hi' => ?_⟩
      rw [diff_add]
      rcases mem_insert.mp hi' with rfl|hi
      · rw [diff_arc,he]
        funext x
        simp [seamAt,e]
      have hn : i ≠ a := by rintro rfl; exact ha hi
      have hz : diff i e = 0 := by
        unfold e
        rw [diff_sub,h i a,diff_comm i a,hf i hi,sub_self]
      rw [hf i hi,diff_prefix hn,hz]
      funext x
      simp [arcSum]
  obtain ⟨f,hf⟩ := hu univ
  exact ⟨f,funext fun i => hf i (mem_univ _)⟩

end Exciton.Boreas.Vortex
