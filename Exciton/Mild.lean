module

public import Exciton.Sources

/-! From local commutators to the uniform word estimate, with both chemical potentials present. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

section
variable {I : Type} [Fintype I] [DecidableEq I] {K R : Op I} {a : ℝ}

def Mild (R : Op I) := ∀ (K : Op I) (u : I) (p : Bool),
    Cost K 0 (bracket (Exciton.bit u p) R) (1/100000)

theorem Mild.turn (h : Mild R) : Mild Rᵀ := by
  intro K u p
  have ht := ((h Kᵀ u (!p)).turn).neg
  rw [transpose_transpose] at ht
  have he : -(bracket (bit u (!p)) R)ᵀ = bracket (Exciton.bit u p) Rᵀ := by
    change -(bit u (!p) * R - R * bit u (!p))ᵀ = bit u p * Rᵀ - Rᵀ * bit u p
    rw [transpose_sub,transpose_mul,transpose_mul,bit_transpose,Bool.not_not,neg_sub]
  rwa [he] at ht

theorem Cost.commutator (h : Cost K 0 R a) (u : I) (p : Bool) :
    Cost K 0 (bracket (Exciton.bit u p) R) (4 * a) := by
  have hc := Cost.bit (K:=K) u p
  exact ((hc.prod h).sub (h.prod hc)).mono (le_of_eq (by ring))

end

variable {X : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {K R : Op (Mode X)} {u : Mode X} {z : Source} {β : ℝ}

theorem Mild.low (h : Mild R) (hb : 0 < β) (hz : Strip β z) (d : Pairing X) :
    Low (base d β z + R) := by
  intro u
  have h₁ := rate_lower hb hz d u
  refine ⟨_,h₁,?_⟩
  rw [defect_eq]
  exact (h _ u true).neg.mono (by linarith)

theorem Mild.gap (h : Mild R) (hb : 0 < β) (hz : Strip β z) (d : Pairing X) :
    Gap (shifted d (freeGen d + R) β z) := by
  rw [base_plus,Gap,transpose_add,base_transpose]
  exact ⟨h.low hb hz d,h.turn.low hb hz d⟩

theorem Mild.bound (h : Mild R) (hb : 2000 ≤ β) (hz : Strip β z) (d : Pairing X) :
    let W := shifted d (freeGen d + R) β z
    partition W β ≠ 0 ∧ Envelope W β ‖partition W β‖ := by
  have hg := h.gap (by linarith) hz d
  exact ⟨zero_free hg hb,uniform hg hb⟩

theorem cost_root : ‖invRoot‖ ≤ 1 := by
  rw [invRoot,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_le_one_of_one_le₀ (by norm_num)

theorem cost_field (K : Op (Mode X)) (d : Pairing X) (x : X) (b p : Bool) :
    Cost K 0 (field d x b p) 4 := by
  have hr (y : X) : Cost K 0 (raw d y b p) 2 := Cost.bit ..
  rw [field]
  split
  · exact (hr x).mono (by norm_num)
  split
  · exact (((hr _).sub (hr _)).smul _).mono (by linarith [cost_root])
  exact (((hr _).add (hr _)).smul _).mono (by linarith [cost_root])

theorem cost_step (K : Op (Mode X)) (d : Pairing X) (x y : X) (b : Bool) :
    Cost K 0 (step d x y b) 16 :=
  ((cost_field K d x b true).prod (cost_field K d y b false)).mono (by norm_num)

theorem cost_insertion (K : Op (Mode X)) (d : Pairing X) (x y : X) :
    Cost K 0 (Orbital.insertion d x y) 256 :=
  ((cost_step K d x y false).prod (cost_step K d x y true)).mono (by norm_num)

theorem cost_interaction (K : Op (Mode X)) (d : Pairing X) (x : X) :
    Cost K 0 (interaction d x) 272 :=
  ((cost_step K d x x false).prod (Cost.one.sub (cost_step K d x x true))).mono (by norm_num)

end Exciton.Cold
