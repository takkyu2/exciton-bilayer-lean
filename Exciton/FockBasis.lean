module

public import Exciton.Vacuum

/-! Cardinality-independent construction of an intertwining matrix from a vacuum vector. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

variable {M J : Type} [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    {c : M → Bool → Mat J} {x y : M} {s : Finset M}

variable {v : J → ℂ}

theorem Formed.kill {w : J → ℂ} (hw : Formed c v s w) (h : Canonical c)
    (hv : c x false *ᵥ v = 0) (hx : x ∉ s) : c x false *ᵥ w = 0 := by
  induction hw with
  | empty => exact hv
  | @more s w y _ _ ih =>
    have he : x ≠ y := fun he => hx (mem_insert.mpr (.inl he))
    rw [addMode,mulVec_smul,h.move he,ih (fun h => hx (mem_insert_of_mem h)),mulVec_zero,
      neg_zero,smul_zero]

theorem Formed.step {w : Finset M → J → ℂ} (hw : ∀ t, Formed c v t (w t)) (h : Canonical c)
    (hv : ∀ x, c x false *ᵥ v = 0) (hx : x ∉ s) :
    c x true *ᵥ w s = jw x s • w (insert x s) ∧ c x true *ᵥ w (insert x s) = 0 ∧
    c x false *ᵥ w s = 0 ∧ c x false *ᵥ w (insert x s) = jw x s • w s := by
  have he : w (insert x s) = addMode c x s (w s) :=
    (hw _).unique h (.more x hx (hw _))
  have hk := (hw s).kill h (hv x) hx
  have hc := h.anti x x false true
  rw [ite_eq_left (by simp),← eq_sub_iff_add_eq] at hc
  rw [he,addMode,smul_smul,jw_sq,one_smul,mulVec_smul,mulVec_mulVec,h.square,zero_mulVec,
    smul_zero,mulVec_smul,mulVec_mulVec,hc,sub_mulVec,one_mulVec,← mulVec_mulVec,hk,mulVec_zero,
    sub_zero]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Formed.action {w : Finset M → J → ℂ} (hw : ∀ t, Formed c v t (w t)) (h : Canonical c)
    (hv : ∀ x, c x false *ᵥ v = 0) (x : M) (p : Bool) (s : Finset M) :
    c x p *ᵥ w s =
      if decide (x ∈ s) = !p then jw x s • w (flipAt x s) else 0 := by
  by_cases hx : x ∈ s
  · obtain ⟨_,h₁,_,h₂⟩ := Formed.step hw h hv (notMem_erase x s)
    have hj : jw x (s.erase x) = jw x s := by simpa [flipAt,hx] using jw_own x s
    rw [insert_erase hx] at h₁ h₂
    cases p <;> simp [h₁,h₂,flipAt,hx,hj]
  obtain ⟨h₁,_,h₂,_⟩ := Formed.step hw h hv hx
  cases p <;> simp [h₁,h₂,flipAt,hx]

theorem bit_transpose (x : M) (p : Bool) (s t : Finset M) :
    bit x p t s = bit x (!p) s t := by
  simpa [conjTranspose_apply,bit_apply,Complex.star_def,apply_ite (starRingEnd ℂ)] using
    congrArg (fun A => A s t) (bit_adj x p)

omit [Fintype J] [DecidableEq J] in
theorem bit_right (V : Matrix J (Finset M) ℂ) (x : M) (p : Bool) (i : J) (s : Finset M) :
    (V * bit x p) i s = if decide (x ∈ s) = !p then jw x s * V i (flipAt x s) else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [bit_transpose x p s]
  by_cases h : decide (x ∈ s) = !p <;> simp [bit,h,mul_comm]

theorem Canonical.intertwiner [Nonempty J] (h : Canonical c) :
    ∃ V : Matrix J (Finset M) ℂ, V ≠ 0 ∧ ∀ x p, c x p * V = V * bit x p := by
  obtain ⟨v,hv,hc⟩ := h.vacuum univ
  choose w hw using formed_exists c v
  let V := Matrix.of fun i s => w s i
  refine ⟨V,?_,?_⟩
  · intro he
    apply hv
    rw [← (hw ∅).nil rfl]
    ext i
    exact congrArg (fun A => A i ∅) he
  intro x p
  ext i s
  rw [bit_right]
  change (c x p *ᵥ w s) i = _
  rw [Formed.action hw h (fun x => hc x (mem_univ x))]
  split <;> rfl

end Orbital
end Exciton
