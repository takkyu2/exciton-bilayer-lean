module

public import Exciton.VortCycle

/-! Plane flux as an iterated sum, and its invariance under the Bianchi identity. -/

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


theorem loop_flux (q : Faces N) (x : Point N) (h : i ≠ j) :
    loopSum j (loopSum i (plaq q i j)) x = flux q x i j := by
  classical
  let g (p : ZMod (N j) × ZMod (N i)) := put (put x j p.1) i p.2
  simp only [loopSum,plaq,flux,← sum_filter]
  rw [← Fintype.sum_prod_type' (fun u v => q (put (put x j u) i v) i j)]
  refine sum_bij (fun p _ => g p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _
    refine mem_filter.mpr ⟨mem_univ _,fun k hk hl => ?_⟩
    unfold g
    rw [put_ne _ _ hk,put_ne _ _ hl]
  · intro p _ v _ he
    refine Prod.ext ?_ ?_
    · simpa only [g,put_ne _ _ h.symm,put_same] using congrFun he j
    simpa only [g,put_same] using congrFun he i
  intro z hz
  refine ⟨(z j,z i),mem_univ _,?_⟩
  funext k
  simp only [g]
  by_cases hi : k = i
  · subst k; simp
  rw [put_ne _ _ hi]
  by_cases hj : k = j
  · subst k; simp
  rw [put_ne _ _ hj]
  exact ((mem_filter.mp hz).2 k hi hj).symm

theorem neutral.loop (hn : neutral q) (h : i ≠ j) :
    loopSum j (loopSum i (plaq q i j)) = 0 :=
  funext fun x => (loop_flux q x h).trans (hn _ _ _)

omit [Fintype ι] in
theorem Cycle.cross (hc : Cycle q) (hi : a ≠ i) (hj : j ≠ i) :
    diff a (loopSum i (plaq q i j)) = diff j (loopSum i (plaq q i a)) := by
  rw [diff_loop hi,diff_loop hj]
  apply sub_eq_zero.mp
  rw [← loop_sub,hc.closed,loop_diff]

omit [Fintype ι] in
theorem Cycle.plane (hc : Cycle q) (hi : a ≠ i) (hj : a ≠ j) (h : i ≠ j)
    (c : ZMod (N a)) (hz : ∀ x, q (put x a c) = 0) :
    loopSum j (loopSum i (plaq q i j)) = 0 := by
  refine flat_loop_zero ?_ c (fun x => loop_apply_zero fun v => loop_apply_zero fun w => ?_)
  · rw [diff_loop hj,hc.cross hi h.symm,loop_diff]
  rw [plaq,put_swap x _ _ hj,put_swap _ _ _ hi,hz]
  rfl

end Exciton.Boreas.Vortex
