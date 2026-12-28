module

public import Exciton.ColoredWord
public import Exciton.TipCost
public import Exciton.AdmissibleRows

/-! The mixed current derivative is controlled relative to the physical canonical trace. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}
open Rotation Orbital
variable {Λ : T → Mat (Fock Z)}
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₀ : Fin n}
variable {F : (Fin n × T) → ℂ}
variable {J : ι → Mat (Fock Z)} {ζ : ℂ}

theorem response_control [Nonempty T] (hr : Routed D.label G g α) (hd : G.Degree d)
    (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hm : D.margin m p) (ho : SpanOK p K d L n γ b (tipCap L K b) t τ)
    (hδ : ∀ i, |δ i| ≤ 2) (hW : ‖W‖ ≤ 1) (o : Fin n × T) :
    Control (Expansion.mixed (D.response G (bundle α g 0)
      (jab G (bundle α g 0) D.localQ δ) (W * sectionAt Z m m) τ t o))
      univ (27 * D.packet α g 0 m (n*τ) t) L := by
  let V := bundle α g 0
  let J := jab G V D.localQ δ
  let M := W * sectionAt Z m m
  let r := D.packet α g 0 m (n*τ) t
  have hr' : 0 ≤ r := mass_ge (section_cut ..) (D.thermal_adj (bundle_adj α g 0) _ _)
  refine control_deriv (f:=fun ζ S => D.colored G V J M τ t o ζ (mask S)) ?_
    (fun S => slope_line ..) ?_
  · intro S
    exact (book_diff M _ _ _ _).comp
      ((differentiable_const _).add (Differentiable.fun_smul (fun z : ℂ => (hasDerivAt_id' z).differentiableAt) (differentiable_const _)))
  intro ζ hz
  refine region_bound (D.colored_along G V J M τ t o ζ) (by change 0 ≤ 27*r; positivity) ?_
  intro S F hf ha
  rw [D.colored_trace]
  let q := atTime (insert o S)
  have hh := D.stripe_bound (z':=fun j a => F (j,a)) (V':=D.tip G V δ o ζ F)
    (q:=q) hr hd hb hw hg hK hm (by unfold tipCap; positivity) ho
    (fun _ _ => D.tip_bound hK hb hw hδ hz hf)
    (fun _ _ _ hu => D.tip_zero hr hu)
    (fun _ _ _ hu => D.tip_remote hr hu)
    (fun _ _ hu => D.tip_outside (fun p hp => ha p hp) hu)
    (fun _ _ => D.tip_keep _) (fun _ _ => hf _)
    (fun j a h => ha (j,a) fun hx => h (atTime_mem.mpr (mem_insert_of_mem hx))) hW
  refine hh.trans ?_
  have hs : ∑ j, ((q j).card:ℝ) * Expansion.cost L ≤ 1 + S.card * Expansion.cost L := by
    rw [← Finset.sum_mul,← Nat.cast_sum,time_card]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_insert_le o S))
      (cost_pos _).le).trans ?_
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add_left (by rw [Expansion.cost,div_le_iff₀ (by positivity)]; simp) _
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs)
    (show 0 ≤ 9*r by positivity)).trans ?_
  rw [Real.exp_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le)
      (show 0 ≤ 9*r by positivity)).trans_eq (by unfold r; ring)

end Layout


end Embed

end Exciton
