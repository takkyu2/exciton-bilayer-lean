module

public import Exciton.LinkCover

/-! Reconstruction of the entire second-order operator from the spin law in all spectator slices. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}
variable {F ι : Type} [Fintype F] [DecidableEq ι]
    {u : Net Z F} {i : ι} {α : F → ι} {ψ : F → ℝ}

theorem reconstruct (he : Function.Injective (Sum.elim p q))
    (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card ≤ L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card ≤ O'.card)
    (hc : UniformColor p q u α i L O' δ) (hm : UniformPhase p q u α i ψ θ)
    (hv : Covered p q u α i) {P : Mat (Fock Z)}
    (hh : Well (isolated p g U + isolated q f U) P γ) :
    ∃ V : Fock (Extras p q) → Matrix (Both X Y) (Fock Z) ℂ,
      (∀ r, V r * (V r)ᴴ = 1) ∧ (∑ r, (V r)ᴴ * V r = 1) ∧
      -(P * bundle α u ψ i * green hh.adj * bundle α u ψ i * P) =
        ∑ r, corner (V r) (onFrame h k L O' (entries p q u α i) δ θ) := by
  obtain ⟨V,ho,hi,ht⟩ := together he h.proper k.proper hc.aligned U θ
  refine ⟨V,ho,hi,?_⟩
  rw [← hv.to_matrix he hm]
  exact rebuild hi fun r => (ht r).spin h hs hx k ks hy hc.aligned hh

omit [Fintype Z] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem Covered.nonzero (h : Covered p q u α i) (hp : ∀ r, 0 < u.amp r) {r : F}
    (hr : α r = i) : entries p q u α i ≠ 0 := by
  obtain ⟨x,y,he⟩ := h r hr
  intro hz
  have ha := congrArg (fun M => M x y) hz
  simp only [entries,of_apply,Matrix.zero_apply,Complex.ofReal_eq_zero] at ha
  refine (ne_of_gt ?_) ha
  refine sum_pos' (fun k _ => ?_) ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,?_⟩
  · split
    · exact (hp _).le
    exact le_rfl
  rw [ite_eq_left he]
  exact hp r


end Embed

end Exciton
