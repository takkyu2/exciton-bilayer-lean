module

public import Exciton.Bond

/-! Ward identities in a canonical sector. All identities hold also at complex values of the twist. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Weak
open Expansion NormedSpace

variable {J X E : Type} [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]

def bracket (D : Mat J) : Mat J →ₗ[ℂ] Mat J where
  toFun M := D * M - M * D
  map_add' M N := by simp only [mul_add,add_mul]; abel
  map_smul' c M := by rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub]; rfl

theorem bracket_mul (D M N : Mat J) : bracket D (M*N) =
    bracket D M * N + M * bracket D N := by
  change D * (M*N) - M*N*D = (D*M-M*D)*N + M*(D*N-N*D)
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

theorem bracket_real (D M : Mat J) (s : ℝ) : bracket D (s • M) = s • bracket D M := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

@[simp] theorem bracket_one (D : Mat J) : bracket D 1 = 0 := by
  change D*1 - 1*D = _
  simp

theorem trace_bracket (D M : Mat J) : (exp M * bracket D M).trace = 0 := by
  change (exp M * (D*M - M*D)).trace = _
  rw [Matrix.mul_sub,trace_sub,← Matrix.mul_assoc,trace_mul_cycle,
    (Commute.refl M).exp_right.eq,Matrix.mul_assoc,sub_self]

theorem trace_selection {D M N : Mat J} {c : ℂ} (hc : c ≠ 0)
    (hm : bracket D M = 0) (hn : bracket D N = c • N) : (exp M * N).trace = 0 := by
  have h : Commute D M := sub_eq_zero.mp hm
  have h₁ : bracket D (exp M) = 0 := sub_eq_zero.mpr h.exp_right.eq
  have h₂ : (bracket D (exp M * N)).trace = 0 := by
    change (D * (exp M * N) - (exp M * N)*D).trace = 0
    rw [trace_sub,trace_mul_comm,sub_self]
  rw [bracket_mul,h₁,zero_mul,zero_add,hn,Matrix.mul_smul,trace_smul,smul_eq_mul] at h₂
  exact (mul_eq_zero.mp h₂).resolve_left hc

def number {m : ℕ} (u : X → ℝ) (s : Fixed X m) : ℂ := (↑(∑ x ∈ s.val, u x) : ℂ) * Complex.I
def charge (m : ℕ) (u v : X → ℝ) : Mat (Sector X m) :=
  diagonal (fun s => number u s.1 + number v s.2)

theorem number_move {m : ℕ} (u : X → ℝ) {x y : X} {s t : Fixed X m} (h : O m x y s t ≠ 0) :
    number u s - number u t = (↑(u x - u y) : ℂ) * Complex.I := by
  have h' := potential_jump u (s := (s,s)) (r := (t,t)) h
  simp only [potential] at h'
  rw [number,number,← sub_mul,← Complex.ofReal_sub,h']

theorem charge_apply (m : ℕ) (u v : X → ℝ) (A : Mat (Sector X m)) (s t : Sector X m) :
    bracket (charge m u v) A s t =
    (number u s.1 - number u t.1 + (number v s.2 - number v t.2)) * A s t := by
  change (charge m u v*A-A*charge m u v) s t = _
  rw [charge,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

theorem charge_left (m : ℕ) (u v : X → ℝ) (x y : X) :
    bracket (charge m u v) (O m x y ⊗ₖ 1) =
    ((↑(u x - u y) : ℂ) * Complex.I) • (O m x y ⊗ₖ (1 : Mat (Fixed X m))) := by
  ext s t
  rw [charge_apply,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply]
  by_cases h : O m x y s.1 t.1 = 0
  · simp [h]
  by_cases he : s.2 = t.2 <;> simp [Matrix.one_apply,he,number_move u h]

theorem charge_right (m : ℕ) (u v : X → ℝ) (x y : X) :
    bracket (charge m u v) (1 ⊗ₖ O m x y) =
    ((↑(v x - v y) : ℂ) * Complex.I) • ((1 : Mat (Fixed X m)) ⊗ₖ O m x y) := by
  ext s t
  rw [charge_apply,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply]
  by_cases h : O m x y s.2 t.2 = 0
  · simp [h]
  by_cases he : s.1 = t.1 <;> simp [Matrix.one_apply,he,number_move v h]

theorem charge_pair (m : ℕ) (u v : X → ℝ) (x y : X) :
    bracket (charge m u v) (O m x y ⊗ₖ O m x y) =
    ((↑(u x - u y) : ℂ) * Complex.I + (↑(v x - v y) : ℂ) * Complex.I) •
      (O m x y ⊗ₖ O m x y) := by
  ext s t
  rw [charge_apply,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply]
  by_cases h : O m x y s.1 t.1 = 0
  · simp [h]
  by_cases h' : O m x y s.2 t.2 = 0
  · simp [h']
  rw [number_move u h,number_move v h']

theorem charge_local (m : ℕ) (u v : X → ℝ) (U β : ℝ) :
    bracket (charge m u v) (localPart X m U β) = 0 := by
  simp [localPart,charge_pair]

theorem charge_link (m : ℕ) (u v : X → ℝ) (x y : X) (c d : ℂ) :
    bracket (charge m u v) (link m x y c d) =
      link m x y (c * ((u x - u y : ℝ) : ℂ) * Complex.I)
        (d * ((v x - v y : ℝ) : ℂ) * Complex.I) := by
  rw [link,map_add,map_smul,map_smul,charge_left,charge_right,smul_smul,smul_smul,
    ← mul_assoc,← mul_assoc,link]

theorem charge_bond_eq {g : Net X E} (m : ℕ) {u v : X → ℝ} (β : ℝ) (A B : E → ℝ) (z : ℂ)
    {i : E} (h₁ : u (g.dst i) = u (g.src i)) (h₂ : v (g.dst i) = v (g.src i)) :
    bracket (charge m u v) (bond g m β A B z i) = 0 := by
  simp only [bond,bracket_real,map_add,charge_link,h₁,h₂,sub_self,Complex.ofReal_zero,
    mul_zero,zero_mul]
  simp [link]

end Weak
end Exciton
