module

public import Exciton.Response

/-! Stability of the canonical partition function under real changes of one or many hopping amplitudes. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Weak
set_option backward.isDefEq.respectTransparency false

open Expansion
open scoped ComplexConjugate Kronecker
variable {X E Y : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {g : Net X E} {Ω I T : Finset E} {m d n C Δ : ℕ} {U β b t x : ℝ} {A B : E → ℝ}
    {a : X → Y} {z : ℂ} {y : E → ℂ} {f f' : E → ℝ}

def reweight (g : Net X E) (Ω : Finset E) (f : E → ℝ) : Net X E :=
  ⟨g.dst,g.src,fun i => if i ∈ Ω then f i * g.amp i else g.amp i⟩

def Flexible (g : Net X E) (Ω : Finset E) (m : ℕ) (U β b x : ℝ) :=
  ∀ f f' : E → ℝ, (∀ i ∈ Ω, |f i| ≤ b) → (∀ i ∈ Ω, |f' i| ≤ b) →
  ∀ e ∈ Ω, (∀ i ∈ Ω, i ≠ e → f' i = f i) →
    Z (reweight g Ω f') m U β 0 0 ≤ Real.exp x * Z (reweight g Ω f) m U β 0 0

omit [Fintype E] [Fintype X] [DecidableEq X] in
theorem reweight_one (g : Net X E) (Ω : Finset E) : reweight g Ω 1 = g := by
  simp [reweight]

theorem Flexible.many (h : Flexible g Ω m U β b x) (hb : 1 ≤ b)
    (hf : ∀ i ∈ Ω, |f i| ≤ b) {S : Finset E} (hs : S ⊆ Ω)
    (hx : ∀ i ∈ Ω, i ∉ S → f i = 1) :
    Z (reweight g Ω f) m U β 0 0 ≤ (Real.exp x)^S.card * Z g m U β 0 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have he : reweight g Ω f = g := by
      have hh (i : E) : (if i ∈ Ω then f i * g.amp i else g.amp i) = g.amp i := by
        split
        next hi => rw [hx i hi (notMem_empty _),one_mul]
        rfl
      simp only [reweight,hh]
    simp [he]
  | @insert e S hn ih =>
    let f₀ := Function.update f e 1
    have h₀ (i) (hi : i ∈ Ω) : |f₀ i| ≤ b := by
      by_cases he : i = e
      · subst i; simpa [f₀] using hb
      simpa only [f₀,Function.update_of_ne he] using hf i hi
    have hm := h _ _ h₀ hf e (hs (mem_insert_self ..)) (by
      intro i _ hi
      simp [f₀,hi])
    have hv := ih h₀ ((subset_insert ..).trans hs) (by
      intro i hi hne
      by_cases he : i = e
      · subst i; simp [f₀]
      exact (Function.update_of_ne he ..).trans (hx i hi (by simp [he,hne])))
    rw [card_insert_of_notMem hn,pow_succ',mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)

end Exciton.Weak
