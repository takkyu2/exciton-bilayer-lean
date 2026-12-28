module

public import Exciton.Small

/-! Local charge commutators under the orbital rotation. A test potential is constant on each matched pair, with independent values for the two strings. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {I X E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {d : Pairing X} {g : Net X E} {Ω : Finset E} {x y : X}
    {v : Mode X → ℂ} {l : E → ℂ}

def meter (v : I → ℂ) : Op I := diagonal (fun s => ∑ i ∈ s, v i)

def sign (p : Bool) (z : ℂ) := if p then z else -z

theorem bit_meter (v : I → ℂ) (u : I) (p : Bool) :
    bracket (meter v) (bit u p) = sign p (v u) • bit u p := by
  ext s t
  change (meter v * bit u p - bit u p * meter v) s t = _
  rw [meter,Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases hb : bit u p s t = 0
  · simp [hb]
  rw [bit_apply] at hb
  split at hb
  · next h =>
    obtain ⟨rfl,rfl⟩ := h
    by_cases hs : u ∈ s
    · simp only [hs,decide_true,sign,ite_true,flipAt,← add_sum_erase s v hs]
      ring
    simp only [hs,decide_false,sign,Bool.false_eq_true,ite_false,flipAt,sum_insert hs]
    ring
  contradiction

def generatorQ (d : Pairing X) (v : Mode X → ℂ) : Op (Mode X) :=
  meter (fun u => sign (d.high u.1) (v u))

def Parallel (d : Pairing X) (v : Mode X → ℂ) := ∀ x b, v (d.mate x,b) = v (x,b)

theorem raw_meter (d : Pairing X) (v : Mode X → ℂ) (x : X) (b p : Bool) :
    bracket (generatorQ d v) (raw d x b p) = sign p (v (x,b)) • raw d x b p := by
  rw [generatorQ,raw,bit_meter]
  cases d.high x <;> cases p <;> simp [sign]

theorem field_meter (hv : Parallel d v) (x : X) (b p : Bool) :
    bracket (generatorQ d v) (field d x b p) = sign p (v (x,b)) • field d x b p := by
  unfold field
  split_ifs <;> simp only [map_smul,map_sub,map_add,raw_meter,hv x b,smul_sub,
    smul_add,smul_comm invRoot]

theorem step_meter (hv : Parallel d v) (x y : X) (b : Bool) :
    bracket (generatorQ d v) (step d x y b) =
      (v (x,b) - v (y,b)) • step d x y b := by
  simp [step,bracket_mul,field_meter hv,sign,sub_eq_add_neg,add_smul]

theorem interaction_meter (hv : Parallel d v) (x : X) :
    bracket (generatorQ d v) (interaction d x) = 0 := by
  simp [interaction,bracket_mul,step_meter hv]

theorem diagonal_meter (d : Pairing X) (v : Mode X → ℂ) (f : Space X → ℂ) :
    bracket (generatorQ d v) (diagonal f) = 0 := by
  apply sub_eq_zero.mpr
  rw [generatorQ,meter,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  ext s
  exact mul_comm ..

theorem model_meter (hv : Parallel d v) (g : Net X E) (Ω : Finset E) (U β : ℝ)
    (A B : E → ℝ) (w : ℂ) (l : E → ℂ) (z : Source) :
    bracket (generatorQ d v) (shifted d (model d g Ω U A B w l) β z) =
      ∑ i ∈ Ω, l i • bracket (generatorQ d v) (edge d g A B w i) := by
  simp [shifted,source,model,freeGen,diagonal_meter,drive,interaction_meter hv]

theorem edge_meter_zero (hv : Parallel d v) {e : E}
    (h : ∀ b, v (g.dst e,b) = v (g.src e,b)) (A B : E → ℝ) (w : ℂ) :
    bracket (generatorQ d v) (edge d g A B w e) = 0 := by
  simp [edge,pairLine,step_meter hv,h]

theorem separate_zero (hv : Parallel d v)
    (hx : v (x,false) = 1) (hy : v (y,false) = 0) (hh : v (x,true) = v (y,true))
    (he : ∀ i ∈ Ω, l i ≠ 0 → ∀ b, v (g.dst i,b) = v (g.src i,b))
    (U β : ℝ) (A B : E → ℝ) (w : ℂ) (z : Source) :
    (exp (β • shifted d (model d g Ω U A B w l) β z) * Orbital.insertion d x y).trace = 0 := by
  apply trace_selection (D := generatorQ d v) one_ne_zero
  · rw [bracket_real,model_meter hv]
    suffices h : ∑ i ∈ Ω, l i • bracket (generatorQ d v) (edge d g A B w i) = 0 by
      rw [h,smul_zero]
    apply sum_eq_zero
    intro i hi
    by_cases h : l i = 0
    · simp [h]
    rw [edge_meter_zero hv (he i hi h),smul_zero]
  simp [Orbital.insertion,bracket_mul,step_meter hv,hx,hy,hh]

end Exciton.Cold
