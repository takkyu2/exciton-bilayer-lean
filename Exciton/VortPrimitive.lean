module

public import Exciton.VortNotch

/-! Compact integer primitive with the transverse correction for a single seam. -/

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


def gutter (o : Point N) (r : ℕ) (q : Faces N) (i j : ι) :=
  arcSum j (notch o r j) (loopSum i (plaq q i j))

def primitive (o : Point N) (r : ℕ) (q : Faces N) (i j : ι) : Lines N := fun k =>
  if k=i then -seamAt i (notch o r i) (gutter o r q i j)
  else arcSum i (notch o r i) (plaq q i k)

omit [Fintype ι]

theorem gutter_diff (hc : Cycle q) (hb : boxed o r q) (hf : fits N r)
    (h : i ≠ j) (hh : loopSum j (loopSum i (plaq q i j)) = 0) (ha : a ≠ i) :
    diff a (gutter o r q i j) = loopSum i (plaq q i a) := by
  unfold gutter
  by_cases he : a = j
  · subst a
    rw [diff_arc,hh]
    funext x
    simp [seamAt]
  rw [diff_prefix he,hc.cross ha h.symm]
  funext x
  rw [arc_diff,loop_apply_zero (x:=put x j (notch o r j)) (by
    intro v
    rw [plaq,put_swap _ _ _ h.symm,hb.cut hf]; rfl),sub_zero]

theorem primitive_ne (o : Point N) (r : ℕ) (q : Faces N) (j : ι) (ha : a ≠ i) :
    primitive o r q i j a = arcSum i (notch o r i) (plaq q i a) := by simp [primitive,ha]

theorem primitive_main (hc : Cycle q) (hb : boxed o r q) (hf : fits N r)
    (h : i ≠ j) (hh : loopSum j (loopSum i (plaq q i j)) = 0) (ha : a ≠ i) :
    plaq (curl (primitive o r q i j)) i a = plaq q i a := by
  have he : primitive o r q i j i = -seamAt i (notch o r i) (gutter o r q i j) := by simp [primitive]
  have d (f : Point N → ℤ) : diff a (-f) = -diff a f := by
    ext; simp only [diff,Pi.neg_apply]; abel
  rw [plaq_curl,primitive_ne _ _ _ _ ha,he,d,diff_seam ha,gutter_diff hc hb hf h hh ha,diff_arc]
  abel

theorem primitive_curl (hc : Cycle q) (hb : boxed o r q) (hf : fits N r)
    (h : i ≠ j) (hh : loopSum j (loopSum i (plaq q i j)) = 0) :
    curl (primitive o r q i j) = q := by
  suffices ∀ k a, plaq (curl (primitive o r q i j)) k a = plaq q k a from
    funext fun x => funext fun k => funext fun a => congrFun (this k a) x
  intro k a
  by_cases he : k = a
  · subst k; rw [(curl_cycle _).diag,hc.diag]
  by_cases hk : k = i
  · subst k; exact primitive_main hc hb hf h hh (Ne.symm he)
  by_cases ha : a = i
  · subst a
    rw [(curl_cycle _).skew,hc.skew k i,primitive_main hc hb hf h hh hk]
  rw [plaq_curl,primitive_ne _ _ _ _ ha,primitive_ne _ _ _ _ hk,diff_prefix hk,
    diff_prefix ha,← arc_sub,hc.closed]
  funext x
  rw [arc_diff]
  simp only [plaq,hb.cut hf,Pi.zero_apply]
  exact sub_zero _

end Exciton.Boreas.Vortex
