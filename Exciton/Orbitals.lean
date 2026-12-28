module

public import Exciton.Equivalence

/-! Anticommutation under real molecular orbital rotations and a particle-hole change on the occupied orbitals. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

/-- A decomposition into singles and ordered dimers. A high orbital is unoccupied
in the reference, a low orbital is occupied in both strings. Singles are simultaneously high or low. -/
structure Pairing (X : Type) where
  mate : X → X
  inv : Function.Involutive mate
  high : X → Bool
  dilute : Bool
  fixed : ∀ x, mate x = x → high x = dilute
  other : ∀ x, mate x ≠ x → high (mate x) = !high x

abbrev Mode (X : Type) := X × Bool
abbrev Space (X : Type) := Finset (Mode X)
variable {X : Type} [Fintype X] [DecidableEq X]

variable {d : Pairing X} {x y : X}

def modelField (u : Mode X) (p : Bool) := ferm u.1 u.2 (if u.2 then !p else p)

theorem model_car (X : Type) [Fintype X] [DecidableEq X] :
    Canonical (modelField (X := X)) := by
  constructor
  · rintro ⟨x,b⟩ p
    cases b <;> simp [modelField,ferm,conjTranspose_kronecker]
  · rintro ⟨x,b⟩ ⟨y,a⟩ p q
    simp only [modelField,ferm_car,Prod.mk.injEq]
    cases b <;> cases a <;> simp

def raw (d : Pairing X) (x : X) (b p : Bool) :=
  bit (x,b) (if d.high x then p else !p)

def invRoot : ℂ := ((Real.sqrt 2 : ℝ):ℂ)⁻¹

@[simp] theorem invRoot_bar : star invRoot = invRoot := by simp [invRoot]
theorem invRoot_two : invRoot * invRoot * 2 = 1 := by
  have h : ((Real.sqrt 2:ℝ) : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
  unfold invRoot
  rw [← mul_inv,← pow_two,h,inv_mul_cancel₀ (by norm_num)]

def field (d : Pairing X) (x : X) (b p : Bool) : Mat (Space X) :=
  if d.mate x = x then raw d x b p else
    if d.high x then invRoot • (raw d (d.mate x) b p - raw d x b p)
    else invRoot • (raw d x b p + raw d (d.mate x) b p)

@[simp] theorem raw_adj (d : Pairing X) (x : X) (b p : Bool) :
    (raw d x b p)ᴴ = raw d x b (!p) := by
  unfold raw
  cases d.high x <;> simp

@[simp] theorem field_adj (d : Pairing X) (x : X) (b p : Bool) :
    (field d x b p)ᴴ = field d x b (!p) := by
  unfold field
  split_ifs <;> simp only [raw_adj,conjTranspose_smul,conjTranspose_add,conjTranspose_sub,invRoot_bar]

section
variable {J : Type} [Fintype J]

def anti (A B : Mat J) := A * B + B * A

theorem anti_add (A B C : Mat J) : anti (A+B) C = anti A C + anti B C := by
  simp only [anti,mul_add,add_mul]; abel
theorem anti_add' (A B C : Mat J) : anti A (B+C) = anti A B + anti A C := by
  simp only [anti,mul_add,add_mul]; abel
theorem anti_sub (A B C : Mat J) : anti (A-B) C = anti A C - anti B C := by
  simp only [anti,mul_sub,sub_mul]; abel
theorem anti_sub' (A B C : Mat J) : anti A (B-C) = anti A B - anti A C := by
  simp only [anti,mul_sub,sub_mul]; abel
theorem anti_smul (a : ℂ) (A B : Mat J) : anti (a • A) B = a • anti A B := by
  rw [anti,Matrix.smul_mul,Matrix.mul_smul,← smul_add,anti]
theorem anti_smul' (a : ℂ) (A B : Mat J) : anti A (a • B) = a • anti A B := by
  rw [anti,Matrix.smul_mul,Matrix.mul_smul,← smul_add,anti]

end

theorem raw_anti (d : Pairing X) (x y : X) (b c p q : Bool) :
    anti (raw d x b p) (raw d y c q) = if x = y ∧ b = c ∧ p ≠ q then 1 else 0 := by
  by_cases he : (x,b) = (y,c)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have ha := bit_unit (x,b) true
    have hb := bit_unit (x,b) false
    simp only [Bool.not_true,Bool.not_false] at ha hb
    unfold raw anti
    cases d.high x <;> cases p <;> cases q <;> simp [ha,hb]
  rw [anti,raw,raw,bit_cross he,ite_eq_right (fun h => he (Prod.ext h.1 h.2.1))]

theorem field_remote (h : x ≠ y) (h' : d.mate x ≠ y) (b c p q : Bool) :
    anti (field d x b p) (field d y c q) = 0 := by
  have h₁ : x ≠ d.mate y := fun he => h' (by rw [he,d.inv y])
  have h₂ := d.inv.injective.ne h
  unfold field
  split_ifs <;> simp only [anti_add,anti_add',anti_sub,anti_sub',anti_smul,anti_smul',
    raw_anti,h,h',h₁,h₂,false_and,ite_false,add_zero,sub_zero,smul_zero]

theorem field_adjacent (hx : d.mate x ≠ x) (b c p q : Bool) :
    anti (field d x b p) (field d (d.mate x) c q) = 0 := by
  rw [field,field,d.inv,d.other x hx,ite_eq_right hx,ite_eq_right (Ne.symm hx)]
  cases d.high x <;> simp [anti_add,anti_add',anti_sub,anti_sub',anti_smul,anti_smul',
    raw_anti,hx,Ne.symm hx]

theorem field_local (d : Pairing X) (x : X) (b c p q : Bool) :
    anti (field d x b p) (field d x c q) = if b = c ∧ p ≠ q then 1 else 0 := by
  by_cases hx : d.mate x = x
  · simp [field,hx,raw_anti]
  have hr (A : Mat (Space X)) : invRoot • invRoot • (A + A) = A := by
    rw [← two_smul ℂ,smul_smul,smul_smul,invRoot_two,one_smul]
  rw [field,field,ite_eq_right hx,ite_eq_right hx]
  cases d.high x <;> simp [anti_add,anti_add',anti_sub,anti_sub',anti_smul,anti_smul',
    raw_anti,hx,Ne.symm hx] <;> split <;> first | exact (by simpa only [smul_add] using hr 1) | exact zero_add _

theorem field_car (d : Pairing X) : Canonical (fun u : Mode X => field d u.1 u.2) := by
  constructor
  · exact fun _ _ => field_adj ..
  rintro ⟨x,b⟩ ⟨y,c⟩ p q
  change anti (field d x b p) (field d y c q) = if (x,b) = (y,c) ∧ p ≠ q then 1 else 0
  by_cases h : x = y
  · subst y
    simp [field_local]
  rw [ite_eq_right (fun he => h (Prod.mk.inj he.1).1)]
  by_cases h' : d.mate x = y
  · subst y
    exact field_adjacent (Ne.symm h) _ _ _ _
  exact field_remote h h' ..

theorem rotate (d : Pairing X) :
    ∃ U : Matrix (Fock X) (Space X) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ x b p, modelField (x,b) p * U = U * field d x b p := by
  have h : Fintype.card (Fock X) = Fintype.card (Space X) := by
    simp [Fock,Space,Mode,Fintype.card_finset,Nat.mul_two,pow_add]
  obtain ⟨U,hu,hv,he⟩ := equivalent (model_car X) (field_car d) h rfl
  exact ⟨U,hu,hv,fun x b => he (x,b)⟩

end Orbital
end Exciton
