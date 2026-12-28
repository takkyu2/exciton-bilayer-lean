module

public import Exciton.Guards
public import Exciton.Metric

/-! Obtain every directed one-body hop on the kernel from the connected physical drift and the local densities. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}

def Linked (g : Net X E) := ∀ x y : X, ∃ k, Spread.Walk g k x y

theorem Guards.bracket (ha : Guards C A) (hb : Guards C B) :
    Guards C (Weak.bracket A B) := (ha.mul hb).sub (hb.mul ha)

omit [DecidableEq I] in
theorem Guards.take (ha : Guards C A) (hb : Guards C B) :
    Guards C (takePart A B) := (ha.mul hb).sub ((ha.mul hb).mul ha)

theorem Ground.bilinears (h : Ground (H g m U 0 0) e M) (hc : M.PosSemidef)
    (hg : Proper g) (hw : ∀ i, 0 < g.amp i) (hl : Linked g) (hu : 0 < U) :
    ∀ x y, Guards M (O m x y) := by
  obtain ⟨hn,ht⟩ := h.guards (generator_eq hg m U 0 0) hu hc
  simp only [drift_adj] at ht
  simp only [O_adj] at hn
  have step (x y : X) (he : nextTo g x y) : Guards M (O m x y) := by
    have hxy : x ≠ y := by
      obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := he
      · exact (hg i).symm
      exact hg i
    have hm := (hn x).take (ht.bracket (hn y))
    rw [take_motion g U m hxy hxy] at hm
    obtain ⟨i,hi⟩ := he.rev
    exact Guards.cancel ((hw i).trans_le (linkWeight_le (fun j => (hw j).le) hi)).ne' hm
  intro x y
  obtain ⟨k,hk⟩ := hl x y
  induction hk with
  | stay => exact hn _
  | @step n u v w hv _ ih =>
    by_cases he : u = w
    · subst w; exact hn _
    have hm := (step _ _ hv).bracket ih
    rwa [lie,ite_eq_left rfl,ite_eq_right he,sub_zero] at hm

theorem select_subsets (hg : ∀ x, Guards M (O m x x)) (s : Finset X) :
    Guards M (diagonal fun i => if s ⊆ i.val then 1 else 0) := by
  induction s using Finset.induction_on with
  | empty =>
    convert Guards.unit M using 1
    ext i j
    by_cases h : i = j <;> simp [h,Matrix.one_apply]
  | @insert x s hx ih =>
    have ht := (hg x).mul ih
    rw [O_diag,diagonal_mul_diagonal] at ht
    convert ht using 1
    congr 1
    funext i
    by_cases hh : x ∈ i.val <;> simp [insert_subset_iff,hh]

theorem select_vector (hg : ∀ x, Guards M (O m x x)) {v : Fixed X m → ℂ}
    (hv : M *ᵥ v = 0) (a : Fixed X m) (ha : v a ≠ 0) : M *ᵥ Pi.single a 1 = 0 := by
  have ht := select_subsets hg a.val v hv
  have he : (diagonal fun i : Fixed X m => if a.val ⊆ i.val then (1:ℂ) else 0) *ᵥ v =
      v a • Pi.single a 1 := by
    funext i
    rw [mulVec_diagonal,Pi.smul_apply]
    by_cases hi : i = a
    · subst i; simp
    have hn : ¬ a.val ⊆ i.val :=
      fun h => hi (Subtype.ext (eq_of_subset_of_card_le h (by rw [i.property,a.property])).symm)
    simp [hn,Pi.single_eq_of_ne hi]
  rw [he,mulVec_smul] at ht
  exact (smul_eq_zero.mp ht).resolve_left ha

end Magnet

end Exciton
