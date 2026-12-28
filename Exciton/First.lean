module

public import Exciton.Navigate

/-! Strict positivity and simplicity of the ground coefficient matrix on connected finite graphs. -/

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

variable {F : Mat (Fixed X m)}

abbrev First (g : Net X E) (U : ℝ) (M : Mat (Fixed X m)) :=
  Ground (H g m U 0 0) (groundEnergy g m U 0 0) M

structure Connected (g : Net X E) (U : ℝ) : Prop where
  proper : Proper g
  positive : ∀ i, 0 < g.amp i
  linked : Linked g
  repels : 0 < U

theorem Connected.sign (h : Connected g U) (hm : m ≤ Fintype.card X)
    (he : First g U M) (hc : M.IsHermitian) : M.PosSemidef ∨ (-M).PosSemidef := by
  let _ := fixed_nonempty hm
  obtain ⟨A,B,ha,hb,hab,rfl,he',_⟩ := signed_ground (H_hermitian g m U 0 0)
    (generator_eq h.proper m U 0 0) h.repels.le hc he
  by_cases hz : A = 0
  · right; simpa [hz] using hb
  have ht := he'.strict ha h.proper h.positive h.linked h.repels hz
  have hh : B = 0 := ht.isUnit.mul_left_cancel (hab.trans (mul_zero A).symm)
  left; simpa [hh] using ha

theorem Connected.rigid (h : Connected g U) (hm : m ≤ Fintype.card X)
    (he : First g U M) (hc : M.IsHermitian) (hz : M.trace = 0) : M = 0 := by
  rcases h.sign hm he hc with hp|hp
  · exact hp.trace_eq_zero_iff.mp hz
  exact neg_eq_zero.mp (hp.trace_eq_zero_iff.mp (by simp [hz]))

theorem Connected.no_traceless (h : Connected g U) (hm : m ≤ Fintype.card X)
    (he : First g U M) (hz : M.trace = 0) : M = 0 := by
  have hd := he.adjoint (generator_eq h.proper m U 0 0)
  have hr := (he.sub hd).smul Complex.I
  have ht : (Complex.I • (M-Mᴴ)).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  have hg := h.rigid hm hr ht (by simp [hz])
  have hc : M.IsHermitian := (sub_eq_zero.mp
    ((smul_eq_zero.mp hg).resolve_left Complex.I_ne_zero)).symm
  exact h.rigid hm he hc hz

theorem Connected.simple (h : Connected g U) (hm : m ≤ Fintype.card X)
    (he : First g U M) (hf : First g U F) (hn : M ≠ 0) :
    F = (F.trace / M.trace) • M := by
  have ht : M.trace ≠ 0 := fun hz => hn (h.no_traceless hm he hz)
  exact sub_eq_zero.mp (h.no_traceless hm (hf.sub (he.smul _))
    (by rw [trace_sub,trace_smul,smul_eq_mul,div_mul_cancel₀ _ ht,sub_self]))

theorem Connected.normalize (h : Connected g U) (hm : m ≤ Fintype.card X)
    (he : First g U M) (hz : M.trace = 1) : M.PosDef := by
  have hd := he.adjoint (generator_eq h.proper m U 0 0)
  have hc : M.IsHermitian :=
    sub_eq_zero.mp (h.no_traceless hm (hd.sub he) (by simp [hz]))
  have hp : M.PosSemidef := by
    rcases h.sign hm he hc with hp|hp
    · exact hp
    have ht := hp.trace_nonneg
    rw [trace_neg,hz] at ht
    norm_num at ht
  exact he.strict hp h.proper h.positive h.linked h.repels
    (fun hm => by simp [hm] at hz)

theorem Connected.ground (h : Connected g U) (hm : m ≤ Fintype.card X) :
    ∃ M : Mat (Fixed X m), M.PosDef ∧ M.trace = 1 ∧ First g U M ∧
      ∀ N : Mat (Fixed X m), First g U N → N = N.trace • M := by
  let _ := fixed_nonempty hm
  let hh := H_hermitian g m U 0 0
  obtain ⟨i,hi⟩ := (lowest hh).1
  let N : Mat (Fixed X m) := Matrix.of (fun x y => (hh.eigenvectorBasis i).ofLp (x,y))
  have hn : N ≠ 0 := by
    intro he
    apply hh.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrArg (fun M : Mat (Fixed X m) => M j.1 j.2) he
  have he : First g U N := by
    have hs := hh.mulVec_eigenvectorBasis i
    rw [hi] at hs
    exact hs
  have ht : N.trace ≠ 0 := fun hz => hn (h.no_traceless hm he hz)
  let M := N.trace⁻¹ • N
  have hM : M.trace = 1 := by unfold M; rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ ht]
  have hm' : First g U M := he.smul _
  refine ⟨M,h.normalize hm hm' hM,hM,hm',fun B hb => ?_⟩
  simpa only [hM,div_one] using h.simple hm hm' hb
    (show M ≠ 0 from fun hz => by simp [hz] at hM)

end Magnet

end Exciton
