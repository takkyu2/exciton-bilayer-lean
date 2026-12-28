module

public import Exciton.Decay

/-! Two hopping magnitudes prescribed by one periodic cell, with no bond removed. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
open Weak

variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {h t : ℝ}

def repeatCell (P N : ι → ℕ) (A : Edge P → ℝ) (e : Bond P N) :=
  A (within P N e.1,e.2)

def TwoValues {E : Type} (w : E → ℝ) (t h : ℝ) :=
  0 < h ∧ h < t ∧ Set.range w = {t,h}

theorem TwoValues.both {E : Type} {w : E → ℝ} (hw : TwoValues w t h) (e : E) :
    w e = t ∨ w e = h :=
  show w e ∈ ({t,h} : Set ℝ) from hw.2.2 ▸ Set.mem_range_self e

theorem TwoValues.pos {E : Type} {w : E → ℝ} (hw : TwoValues w t h) (e : E) : 0 < w e := by
  rcases hw.both e with he | he
  · rw [he]; exact hw.1.trans hw.2.1
  rw [he]; exact hw.1

theorem TwoValues.le {E : Type} {w : E → ℝ} (hw : TwoValues w t h) (e : E) : |w e| ≤ t := by
  rw [abs_of_pos (hw.pos e)]
  exact (hw.both e).elim (fun he => he.le) (fun he => he.trans_le hw.2.1.le)

omit [DecidableEq ι] [Fintype ι] in
theorem within_surj (P N : ι → ℕ) [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] :
    Function.Surjective (within P N) := by
  intro y
  refine ⟨fun i => ↑(y i).val,?_⟩
  funext i
  have h : (y i).val < P i * N i :=
    (y i).val_lt.trans_le (Nat.le_mul_of_pos_right _ (NeZero.pos _))
  rw [within,ZMod.val_natCast_of_lt h,ZMod.natCast_zmod_val]

omit [DecidableEq ι] [Fintype ι] in
theorem TwoValues.periodic {w : Edge P → ℝ} (hw : TwoValues w t h) (N : ι → ℕ)
    [∀ i, NeZero (N i)] : TwoValues (repeatCell P N w) t h := by
  refine ⟨hw.1,hw.2.1,?_⟩
  rw [← hw.2.2]
  apply Set.Subset.antisymm
  · rintro _ ⟨e,rfl⟩
    exact ⟨(within P N e.1,e.2),rfl⟩
  rintro _ ⟨⟨y,i⟩,rfl⟩
  obtain ⟨x,hx⟩ := within_surj P N y
  exact ⟨(x,i),by simp [repeatCell,hx]⟩

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem boundary_iff (x : Box P N) (i : ι) : P i ∣ (x i).val + 1 ↔
    (within P N x i).val + 1 = P i := by
  rw [within_val,Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod]
  have h := Nat.mod_lt (x i).val (NeZero.pos (P i))
  by_cases he : (x i).val % P i + 1 = P i
  · simp [he]
  rw [Nat.mod_eq_of_lt (by omega : (x i).val % P i + 1 < P i)]
  omega

def WeakBoundary {P : ι → ℕ} (w : Edge P → ℝ) (h : ℝ) :=
  ∀ (x : Point P) i, (x i).val + 1 = P i → w (x,i) = h

theorem WeakBoundary.cross {w : Edge P → ℝ} (hw : WeakBoundary w h) (hh : 0 ≤ h) :
    Crossing P N (repeatCell P N w) h := by
  rintro ⟨x,i⟩ hi
  rw [repeatCell,hw _ _ ((boundary_iff x i).mp (mem_face.mp hi)),abs_of_nonneg hh]

omit [Fintype ι] in
theorem internal_value (x : Box P N) (i : ι) :
    within P N (tip (x,i)) = tip (within P N x,i) := by
  funext j
  by_cases he : j = i
  · subst j
    rw [tip_dir,within,tip_dir,Plane.plus_one_val,within]
    split
    · next h =>
      rw [Nat.cast_zero,← Nat.cast_one (R := ZMod (P i)),← Nat.cast_add,h,
        Nat.cast_mul,ZMod.natCast_self,zero_mul]
    rw [Nat.cast_add,Nat.cast_one]
  rw [tip_ne _ he,within,within,tip_ne _ he]

end Torus
end Exciton
