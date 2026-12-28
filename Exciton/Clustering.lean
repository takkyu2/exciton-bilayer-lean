module

public import Exciton.Ward
public import Exciton.Cells

/-! Exponential clustering at weak inter-cell hopping, uniform in filling, intra-cell hopping and interaction. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Weak
open Expansion NormedSpace

variable {X E Y : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {g : Net X E} {a : X → Y} {Δ m : ℕ} {β : ℝ} {Ω S : Finset E} {x y : X}

def Internal (g : Net X E) (a : X → Y) (Ω : Finset E) :=
  ∀ i ∉ Ω, a (g.dst i) = a (g.src i)

theorem absent {d : Y → ℕ} (hS : S ⊆ Ω) (ha : Internal g a Ω) (hd : Lipschitz g a d Ω)
    (hx : d (a x) = 0) (hs : (reach (touches g a (a x)) (joins g a) S).card < d (a y))
    (m : ℕ) (U β : ℝ) (A B : E → ℝ) (z : ℂ) :
    moment Ω (matrix g m U β A B z) (bond g m β A B z)
      (fun _ => block m (exciton x * (exciton y)ᴴ)) (mask S) = 0 := by
  obtain ⟨u,hu,hv,he⟩ := separate hS hd hx hs
  rw [moment,matrix_mask]
  apply trace_selection (D := charge m (u ∘ a) 0) Complex.I_ne_zero
  · rw [map_add,charge_local,zero_add,map_sum]
    apply sum_eq_zero
    intro i hi
    apply charge_bond_eq <;> simp only [Function.comp_apply,Pi.zero_apply]
    rcases keep.mp hi with h|h
    · rw [ha i h]
    exact he i h
  · simp [block_exciton,charge_pair,hu,hv]

/-- A sufficient inverse-temperature condition, imposed only on the selected bonds. -/
def WeakAt (g : Net X E) (β : ℝ) (Ω : Finset E) (Δ : ℕ) :=
  ∀ e ∈ Ω, 4 * |β| * |g.amp e| ≤ allowance (2*Δ)

theorem cluster {d : Y → ℕ} (hg : Proper g) (hm : m ≤ Fintype.card X) (U : ℝ) (A : E → ℝ)
    (ha : Internal g a Ω) (hi : Incidence g a Ω Δ) (hw : WeakAt g β Ω Δ)
    (hd : Lipschitz g a d Ω) (hx : d (a x) = 0) (y : X) :
    ‖G g m U β A x y‖ ≤ 9 / 2 ^ d (a y) := by
  let _ := fixed_nonempty hm
  let W := matrix g m U β A A 1
  let V := bond g m β A A 1
  let L := block m (exciton x * (exciton y)ᴴ)
  let f := moment Ω W V (fun _ => L)
  have he : W = (-β) • H g m U A A := matrix_one hg ..
  have hh : W.IsHermitian := he.symm ▸ H_scale g m U β A A
  have hz := Z_pos g hm U β A A
  have he' : (exp W).trace.re = Z g m U β A A := by rw [he]; rfl
  have hv : ∀ i ∈ Ω, Bound (V i) (allowance (2 * Δ)) := by
    intro i hi
    simpa only [V,Complex.ofReal_one] using (bond_real g m β A A 1 i).mono (hw i hi)
  have hc : Control (mixed (fun S => f (mask S))) Ω (Z g m U β A A) (2*Δ) := by
    have hc := control_moment (obs := fun _ => L) hh (he' ▸ hz.le)
      (W := W) (c := 0) (by rw [sub_self]; exact Bound.zero) hv zero_le_one
      (fun _ _ => differentiable_const _) (fun _ _ => excitation_bound m x y)
    simpa only [Real.exp_zero,one_mul,he'] using hc
  have ht := long_only (touches_degree hi (a x)) hc hz.le (d (a y))
    (fun S hS hs => absent hS ha hd hx hs m U β A A 1)
  have hf : f (mask Ω) = (heat g m U β A A * L).trace := by
    rw [show f = moment Ω W V (fun _ => L) from rfl,moment,active_full,he]
    rfl
  rw [hf] at ht
  rw [G,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,div_le_iff₀ hz]
  refine ht.trans_eq ?_
  ring

end Weak
end Exciton
