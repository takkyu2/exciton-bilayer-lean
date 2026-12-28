module

public import Exciton.OnePair

/-! One strong edge in an otherwise weak cell. No boundary bonds are dropped. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U t h ω : ℝ} (hu : 0 < U) (ht : 0 < t) (hp : ∀ i, 3 ≤ P i) (a : ι)

omit [Fintype ι] [∀ i, NeZero (P i)] in
theorem split_origin (hp : ∀ i, 3 ≤ P i) (a : ι) :
    (0 : Point P) ≠ tip (0,a) := (Torus.proper hp (0 : Edge P → ℝ) (0,a)).symm

include hu ht hp a in
theorem inside_one (x : Point P) (i : ι) :
    inside (sparsePlan hu ht (split_origin hp a)) (x,i) ↔ (x,i) = ((0 : Point P),a) := by
  have hn : tip (x,i) ≠ x := Torus.proper hp (0 : Edge P → ℝ) (x,i)
  change ((x i).val + 1 ≠ P i ∧ group 0 (tip (0,a)) (tip (x,i)) = group 0 (tip (0,a)) x) ↔ _
  rw [grouped hn]
  constructor
  · rintro ⟨he,⟨h,_⟩|⟨h,rfl⟩⟩
    · have hh := congrArg ZMod.val (congrFun h i)
      simp only [tip_dir,Plane.plus_one_val,ite_eq_right he,Pi.zero_apply,ZMod.val_zero] at hh
      omega
    have hi : i = a := by
      by_contra hi
      have hh := congrFun h i
      rw [tip_dir,tip_ne _ hi,Pi.zero_apply,zero_add] at hh
      have := ZMod.one_eq_zero_iff.mp hh
      have := hp i
      omega
    rw [hi]
  · rintro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨by simp only [Pi.zero_apply,ZMod.val_zero]; have := hp i; omega,
      Or.inr ⟨rfl,rfl⟩⟩


def loneTile (hu : 0 < U) (ht : 0 < t) (hp : ∀ i, 3 ≤ P i) (a : ι) :
    Tiling (sparsePlan hu ht (split_origin hp a)) t where
  edge _ := (0,a)
  src := by
    rintro ⟨_ | w,i⟩
    · rfl
    · exact Empty.elim i
  dst := by
    rintro ⟨_ | w,i⟩
    · rfl
    · exact Empty.elim i
  amp := by
    rintro ⟨_ | w,i⟩
    · rfl
    · exact Empty.elim i
  inj := by
    rintro ⟨_ | w,i⟩ ⟨_ | v,j⟩ _
    · have he : i = j := Subsingleton.elim (α := Unit) i j
      subst j
      rfl
    · exact Empty.elim j
    · exact Empty.elim i
    · exact Empty.elim i
  covers := by
    rintro ⟨x,i⟩
    rw [inside_one hu ht hp a x i]
    exact ⟨fun he => ⟨⟨none,()⟩,he.symm⟩,fun ⟨_,he⟩ => he.symm⟩

def sparse (P : ι → ℕ) (a : ι) (t h : ℝ) (e : Edge P) :=
  if e = (0,a) then t else h

theorem lone_weights (hu : 0 < U) (ht : 0 < t) (hp : ∀ i, 3 ≤ P i) (a : ι) (h : ℝ) :
    weights (sparsePlan hu ht (split_origin hp a)) t h = sparse P a t h := by
  ext ⟨x,i⟩
  simp only [weights,sparse,inside_one hu ht hp a]

end Tile

end Exciton
