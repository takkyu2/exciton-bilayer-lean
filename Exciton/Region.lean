module

public import Exciton.OrbitalWard

/-! Even local operators on either side of a cut. No tensor-factor assumptions on fermionic fields. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B P : Op I} {β t r α M : ℝ} {u v : I}
open Weak

def Silent (S : I → Prop) (D : Op I) := ∀ u, S u → ∀ p, bracket D (bit u p) = 0

structure Region (S : I → Prop) (A : Op I) : Prop where
  outside : ∀ u, ¬ S u → ∀ p, bracket (bit u p) A = 0
  inside : ∀ D, Silent S D → bracket D A = 0

def Apart (S : I → Prop) (K : Op I) := ∃ L R, K = L+R ∧ Region S L ∧ Region (fun i => ¬S i) R

variable {S : I → Prop}

theorem Region.zero : Region S 0 := ⟨fun _ _ _ => map_zero _,fun _ _ => map_zero _⟩

theorem Region.add (h : Region S A) (k : Region S B) : Region S (A+B) := by
  constructor
  · intro u hu p
    rw [map_add,h.outside u hu p,k.outside u hu p,zero_add]
  intro D hd
  rw [map_add,h.inside D hd,k.inside D hd,zero_add]

theorem Region.smul (h : Region S A) (a : ℂ) : Region S (a • A) := by
  constructor
  · intro u hu p
    rw [map_smul,h.outside u hu p,smul_zero]
  intro D hd
  rw [map_smul,h.inside D hd,smul_zero]

theorem commute_iff_zero (A B : Op I) : Commute A B ↔ bracket A B = 0 :=
  sub_eq_zero.symm

theorem Region.cross (h : Region S A) (k : Region (fun i => ¬S i) B) :
    Commute A B := by
  rw [commute_iff_zero]
  apply k.inside
  intro i hi p
  exact (commute_iff_zero ..).mp ((commute_iff_zero ..).mpr (h.outside i hi p)).symm

theorem Apart.left (h : Region S A) : Apart S A := ⟨A,0,(add_zero _).symm,h,.zero⟩

theorem Apart.right (h : Region (fun i => ¬S i) A) : Apart S A := ⟨0,A,(zero_add _).symm,.zero,h⟩

theorem Apart.zero : Apart S 0 := .left .zero

theorem Apart.add (h : Apart S A) (k : Apart S B) : Apart S (A+B) := by
  obtain ⟨L,R,rfl,hL,hR⟩ := h
  obtain ⟨U,V,rfl,hU,hV⟩ := k
  exact ⟨L+U,R+V,by abel,hL.add hU,hR.add hV⟩

theorem Apart.smul (h : Apart S A) (a : ℂ) : Apart S (a • A) := by
  obtain ⟨L,R,rfl,hL,hR⟩ := h
  exact ⟨a • L,a • R,smul_add ..,hL.smul a,hR.smul a⟩

theorem Apart.real (h : Apart S A) (a : ℝ) : Apart S (a • A) := by
  rw [← Complex.coe_smul]
  exact h.smul _

theorem Apart.sub (h : Apart S A) (k : Apart S B) : Apart S (A-B) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem Apart.sum {J : Type} (T : Finset J) {f : J → Op I}
    (h : ∀ i ∈ T, Apart S (f i)) : Apart S (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem local_bit (hu : S u) : Region S (bit u true * bit u false) := by
  constructor
  · intro v hv p
    have hu' : u ≠ v := by rintro rfl; contradiction
    have h₁ := eq_neg_of_add_eq_zero_left (bit_cross hu' true p)
    have h₂ := eq_neg_of_add_eq_zero_left (bit_cross hu' false p)
    change bit v p * (bit u true * bit u false) - bit u true * bit u false * bit v p = 0
    rw [Matrix.mul_assoc (bit u true),h₂,Matrix.mul_neg,← Matrix.mul_assoc (bit u true),h₁,
      Matrix.neg_mul,neg_neg,Matrix.mul_assoc,sub_self]
  intro D hd
  simp [bracket_mul,hd u hu]

theorem meter_expand (v : I → ℂ) : meter v =
    ∑ i, v i • (bit i true * bit i false) := by
  have hb (i : I) : bit i true * bit i false = diagonal (fun s : Finset I =>
      if i ∈ s then (1:ℂ) else 0) := by simpa using bit_number i true
  ext s t
  rw [meter,diagonal_apply,Matrix.sum_apply]
  by_cases h : s = t
  · subst t
    simp [Matrix.smul_apply,hb,mul_ite]
  simp [Matrix.smul_apply,hb,h]

theorem apart_meter (S : I → Prop) (v : I → ℂ) : Apart S (meter v) := by
  rw [meter_expand]
  refine Apart.sum _ fun i _ => ?_
  by_cases hi : S i
  · exact .left ((local_bit hi).smul _)
  exact .right ((local_bit (S := fun j => ¬S j) hi).smul _)

end Exciton.Cold
