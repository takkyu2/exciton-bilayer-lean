module

public import Exciton.Torus

/-! Counting edges incident to one cell, and variation of the periodic cell distance. -/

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

def face (P N : ι → ℕ) [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] :=
  (univ : Finset (Bond P N)).filter (fun e => P e.2 ∣ (e.1 e.2).val + 1)

theorem mem_face {e : Bond P N} : e ∈ face P N ↔ P e.2 ∣ (e.1 e.2).val + 1 := by simp [face]

theorem internal (w : Bond P N → ℝ) : Internal (grid w) (cell P N) (face P N) := by
  rintro ⟨x,i⟩ h
  exact (cell_tip x i).trans (ite_eq_right fun he => h (mem_face.mpr he))

def incidenceBound (P : ι → ℕ) := 2 * ((∏ i, P i) * Fintype.card ι)

theorem incident (w : Bond P N → ℝ) :
    Incidence (grid w) (cell P N) (face P N) (incidenceBound P) := by
  classical
  intro v
  have h (f : Bond P N → Box P N)
      (hf : ∀ i : ι, Function.Injective (fun x => f (x,i))) :
      ((face P N).filter fun e => cell P N (f e) = v).card ≤ (∏ i, P i) * Fintype.card ι := by
    rw [← card_point P,← Fintype.card_prod,← card_univ]
    apply card_le_card_of_injOn (fun e => (within P N (f e), e.2)) (fun _ _ => mem_univ _)
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy hxy
    obtain ⟨hw,rfl⟩ := Prod.mk.inj hxy
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact Prod.ext (hf i (cell_ext he hw)) rfl
  let Q (f : Bond P N → Box P N) := (face P N).filter fun e => cell P N (f e) = v
  have hs : (face P N).filter (touches (grid w) (cell P N) v) ⊆ Q Prod.fst ∪ Q tip := by
    intro e he
    obtain ⟨he,h'|h'⟩ := mem_filter.mp he
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨he,h'⟩)
  rw [incidenceBound,two_mul]
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add (h Prod.fst (fun _ => Function.injective_id)) (h tip tip_inj)))

def distance (x y : Point N) := ∑ i, Plane.rad (y i - x i)

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
@[simp] theorem distance_same (x : Point N) : distance x x = 0 := by
  simp [distance,Plane.rad]

theorem distance_step (x y : Point N) (i : ι) :
    distance x (tip (y,i)) ≤ distance x y + 1 ∧ distance x y ≤ distance x (tip (y,i)) + 1 := by
  have hs : ∑ j ∈ univ.erase i, Plane.rad (tip (y,i) j - x j) =
      ∑ j ∈ univ.erase i, Plane.rad (y j - x j) := by
    exact sum_congr rfl fun j hj => by rw [tip_ne y (mem_erase.mp hj).1]
  rw [distance,distance,← add_sum_erase _ _ (mem_univ i),hs,
    ← add_sum_erase univ (fun j => Plane.rad (y j - x j)) (mem_univ i),
    tip_dir,add_sub_right_comm]
  have h := Plane.rad_step (y i - x i)
  omega

theorem distance_lip (w : Bond P N → ℝ) (x : Point N) :
    Lipschitz (grid w) (cell P N) (distance x) (face P N) := by
  rintro ⟨y,i⟩ hi
  have ht : cell P N (tip (y,i)) = tip (cell P N y,i) :=
    (cell_tip y i).trans (ite_eq_left (mem_face.mp hi))
  simpa only [grid,ht] using (distance_step x (cell P N y) i)

end Torus
end Exciton
