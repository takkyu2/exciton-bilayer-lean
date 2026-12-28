module

public import Exciton.Ambient

/-! A normalized positive ground vector in every canonical sector, with a fixed relative phase. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

structure UnitState (g : Net X E) (U : ℝ) (M : Mat (Fixed X m)) : Prop where
  positive : M.PosDef
  unit : star (flat M) ⬝ᵥ flat M = 1
  first : First g U M

theorem UnitState.nonzero (hs : UnitState g U M) : M ≠ 0 := by
  intro hz; have ht := hs.unit; simp [hz] at ht

theorem UnitState.vector (hs : UnitState g U M) : flat M ≠ 0 :=
  fun he => hs.nonzero (flat_inj he)

theorem exists_unit (h : Connected g U) (hm : m ≤ Fintype.card X) :
    ∃ M : Mat (Fixed X m), UnitState g U M := by
  obtain ⟨N,hc,hN,he,_⟩ := h.ground hm
  have hf : flat N ≠ 0 := fun hz => (show N ≠ 0 from by intro hx; simp [hx] at hN) (flat_inj hz)
  let r := (star (flat N) ⬝ᵥ flat N).re
  have hr : 0 < r := weight_pos hf
  have heq : star (flat N) ⬝ᵥ flat N = (r:ℂ) :=
    Complex.ext rfl (dotProduct_star_self_nonneg (flat N)).2.symm
  let z : ℂ := ↑((Real.sqrt r)⁻¹)
  have hz : 0 < z := by unfold z; exact_mod_cast inv_pos.mpr (Real.sqrt_pos.mpr hr)
  refine ⟨z • N,hc.smul hz,?_,he.smul z⟩
  change star (z • flat N) ⬝ᵥ (z • flat N) = 1
  rw [star_smul,smul_dotProduct,dotProduct_smul,heq,smul_eq_mul,smul_eq_mul]
  unfold z
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt hr.le,inv_mul_cancel₀ hr.ne',Complex.ofReal_one]

def Connected.vec (h : Connected g U) (hm : m ≤ Fintype.card X) :=
  Classical.choose (exists_unit h hm)

theorem Connected.unit (h : Connected g U) (hm : m ≤ Fintype.card X) :
    UnitState g U (h.vec hm) := Classical.choose_spec (exists_unit h hm)

theorem UnitState.component (hs : UnitState g U M) (h : Connected g U)
    (hm : m ≤ Fintype.card X) {w : Sector X m → ℂ}
    (he : H g m U 0 0 *ᵥ w = groundEnergy g m U 0 0 • w) :
    (star (flat M) ⬝ᵥ w) • flat M = w := by
  obtain ⟨z,rfl⟩ := same_ground h hm hs.first hs.nonzero he
  rw [dotProduct_smul,hs.unit,smul_eq_mul,mul_one]

theorem UnitState.unique (hs : UnitState g U M) (h : Connected g U)
    (hm : m ≤ Fintype.card X) {N : Mat (Fixed X m)} (ht : UnitState g U N) : N = M := by
  let _ := fixed_nonempty hm
  let z := N.trace / M.trace
  have hz : 0 < z := div_pos ht.positive.trace_pos hs.positive.trace_pos
  have hn : N = z • M := h.simple hm hs.first ht.first hs.nonzero
  have hd : star z = z := Complex.ext (by simp) (by simp [← hz.le.2])
  have hw := ht.unit
  rw [hn,show flat (z • M) = z • flat M by rfl,star_smul,smul_dotProduct,dotProduct_smul,
    hs.unit,hd,smul_eq_mul,smul_eq_mul,mul_one,← sq] at hw
  rcases sq_eq_one_iff.mp hw with h1|h1
  · rwa [h1,one_smul] at hn
  exact (hz.not_ge (by rw [h1]; simp)).elim

end Magnet

end Exciton
