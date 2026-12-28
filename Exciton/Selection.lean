module

public import Exciton.Diagonal
public import Exciton.Through
public import Exciton.Sector

/-! Identification of the canonical sector under the orbital transform. Each charge is fixed separately. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

variable {X : Type} [Fintype X] [DecidableEq X]

variable {d : Pairing X} {V : Matrix (Fock X) (Space X) ℂ}

def original (x y : X) (b : Bool) := modelField (x,b) true * modelField (y,b) false

theorem original_fst (x y : X) : original x y false = singleHop x y ⊗ₖ 1 := by
  simp [original,modelField,ferm,singleHop,← mul_kronecker_mul]

theorem original_snd (x y : X) : original x y true = 1 ⊗ₖ singleHop x y := by
  simp [original,modelField,ferm,singleHop,← mul_kronecker_mul]

def oldCount (b : Bool) (s : Fock X) : ℕ := if b then s.2.card else s.1.card

theorem number_full (X : Type) [Fintype X] [DecidableEq X] :
    ∑ x : X, singleHop x x = diagonal (fun s => (s.card:ℂ)) := by
  ext s t
  by_cases he : s = t
  · subst t
    simp only [Matrix.sum_apply,singleHop_diag,diagonal_apply_eq,← sum_filter]
    simp
  simp [Matrix.sum_apply,singleHop_diag,he]

theorem original_number (X : Type) [Fintype X] [DecidableEq X] (b : Bool) :
    ∑ x : X, original x x b = diagonal (fun s => (oldCount b s:ℂ)) := by
  cases b
  · simp only [original_fst,← kron_sum_left,number_full]
    ext i j
    by_cases h : i.1 = j.1 <;> by_cases k : i.2 = j.2 <;>
      simp [kroneckerMap_apply,diagonal_apply,Matrix.one_apply,Prod.ext_iff,h,k,oldCount]
  · simp only [original_snd,← kron_sum_right,number_full]
    ext i j
    by_cases h : i.1 = j.1 <;> by_cases k : i.2 = j.2 <;>
      simp [kroneckerMap_apply,diagonal_apply,Matrix.one_apply,Prod.ext_iff,h,k,oldCount]

structure Rotation (d : Pairing X) (V : Matrix (Fock X) (Space X) ℂ) : Prop where
  left : Vᴴ * V = 1
  right : V * Vᴴ = 1
  matchField : ∀ x b p, Through V (modelField (x,b) p) (field d x b p)

theorem rotation (d : Pairing X) : ∃ V, Rotation d V := by
  obtain ⟨U,h,k,l⟩ := rotate d
  exact ⟨U,h,k,l⟩

theorem Rotation.step (h : Rotation d V) (x y : X) (b : Bool) :
    Through V (original x y b) (step d x y b) :=
  (h.matchField x b true).mul (h.matchField y b false)

theorem Rotation.count (h : Rotation d V) (b : Bool) :
    Through V (diagonal fun s => (oldCount b s:ℂ))
      (diagonal fun s => (headCount d:ℂ) + read b (qsum d s)) := by
  rw [← original_number,← count_diag]
  exact Through.sum univ (fun x _ => h.step x x b)

theorem Rotation.support (h : Rotation d V) {s : Fock X} {t : Space X} (ht : V s t ≠ 0)
    (b : Bool) : (oldCount b s : ℤ) = (headCount d : ℤ) + read b (qsum d t) := by
  have he := congrArg (fun A => A s t) (h.count b)
  simp only [diagonal_mul,mul_diagonal] at he
  rw [mul_comm (V s t)] at he
  exact_mod_cast (mul_right_cancel₀ ht he)

abbrev keep (m : ℕ) (s : Fock X) := s.1.card = m ∧ s.2.card = m

theorem Rotation.neutral (h : Rotation d V) {s : Fock X} {t : Space X} (ht : V s t ≠ 0) :
    keep (headCount d) s ↔ qsum d t = 0 := by
  have h₁ := h.support ht false
  have h₂ := h.support ht true
  simp only [oldCount,read,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
  rw [keep,Prod.ext_iff]
  simp only [Prod.fst_zero,Prod.snd_zero]
  omega

def select (d : Pairing X) (q : Q) : Mat (Space X) :=
  diagonal (fun t => if qsum d t = q then 1 else 0)

def rows (m : ℕ) (V : Matrix (Fock X) (Space X) ℂ) := V.submatrix (embed m) id

omit [Fintype X] [DecidableEq X] in
theorem embed_inj (m : ℕ) : Function.Injective (embed m (X := X)) := by
  intro i j he
  exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Subtype.ext (Prod.mk.inj he).2)

theorem rows_mul (m : ℕ) (V : Matrix (Fock X) (Space X) ℂ) :
    (rows m V)ᴴ * rows m V = Vᴴ * diagonal (fun s : Fock X => if keep m s then (1:ℂ) else 0) * V := by
  classical
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [rows,conjTranspose_apply,submatrix_apply,id_eq,mul_diagonal,ite_mul,
    mul_ite,mul_one,mul_zero,zero_mul]
  rw [← sum_filter]
  refine sum_bij (fun s _ => embed m s) ?_ ?_ ?_ ?_
  · intro s _
    exact mem_filter.mpr ⟨mem_univ _,s.1.property,s.2.property⟩
  · exact fun _ _ _ _ he => embed_inj m he
  · rintro ⟨s,t⟩ h
    obtain ⟨_,hs,ht⟩ := mem_filter.mp h
    exact ⟨(⟨s,hs⟩,⟨t,ht⟩),mem_univ _,rfl⟩
  exact fun _ _ => rfl

theorem Rotation.rows_left (h : Rotation d V) :
    (rows (headCount d) V)ᴴ * rows (headCount d) V = select d 0 := by
  classical
  have he : Through V (diagonal (fun s => if keep (headCount d) s then (1:ℂ) else 0))
      (select d 0) := by
    ext s t
    rw [diagonal_mul,select,mul_diagonal]
    by_cases ht : V s t = 0
    · simp [ht]
    simp [h.neutral ht]
  rw [rows_mul,Matrix.mul_assoc,he,← Matrix.mul_assoc,h.left,one_mul]

theorem Rotation.compress (h : Rotation d V) {A : Mat (Fock X)} {B : Mat (Space X)}
    (ht : Through V A B) (m : ℕ) : block m A = rows m V * B * (rows m V)ᴴ := by
  have he : A = V * B * Vᴴ := by rw [← ht,Matrix.mul_assoc,h.right,mul_one]
  rw [he,block,submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id,rows,conjTranspose_submatrix]
  rfl

end Orbital
end Exciton
