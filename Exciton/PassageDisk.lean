module

public import Exciton.Passage

/-! A contact difference with time-ordered insertions only pays for the letters actually used. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
variable {A : Type} {w p : A → ℝ} {Y : A → Mat (Fock Z)} {l : List A}
variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
open Passage

/-- A silent clock has price one. A selected local matrix is charged only on its support. -/
def Priced (j : Z → T) (d : ℕ) (M : Mat (Fock Z)) (p : ℝ) :=
  (M = 1 ∧ 1 ≤ p) ∨ ∃ s, Based j s M ∧ Real.exp (2*((s.card*d:ℝ))) * ‖M‖ ≤ p

omit [Fintype T] [DecidableEq T] in
theorem Priced.nonneg {j : Z → T} {q : ℝ} (hp : Priced j d M q) : 0 ≤ q := by
  rcases hp with ⟨-,hp⟩ | ⟨s,-,hp⟩
  · exact zero_le_one.trans hp
  exact le_trans (by positivity) hp

omit [Fintype T] [DecidableEq T] in
theorem ticket_nonneg {j : Z → T} (hp : ∀ a ∈ l, Priced j d (Y a) (p a)) :
    0 ≤ (l.map p).prod := by
  induction l with
  | nil => exact zero_le_one
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_nonneg (hp a (List.mem_cons_self ..)).nonneg
      (ih fun i hi => hp i (List.mem_cons_of_mem _ hi))

include h in
theorem tickets (hv : D.Anchored G V F) (hG : G.Degree d) (hp : Packed G.near J)
    {z : ι → ℂ} (hz : ∀ i ∈ J, ‖z i‖*|t| ≤ focusRadius d γ b)
    (hy : ∀ a ∈ l, Priced D.label d (Y a) (p a)) :
    ∀ a ∈ l, ‖actBy (D.rotorSum h J t z) (Y a)‖ ≤ p a := by
  intro a ha
  rcases hy a ha with ⟨he,hp'⟩|⟨s,hs,hp'⟩
  · rwa [he,act_trivial (Commute.one_right _),norm_one]
  exact (D.act_local h hv hG hp hz hs).trans hp'

def pathTest (G : Links T ι) (V : ι → Mat (Fock Z)) (F : Finset ι) (β t : ℝ)
    (M N : Mat (Fock Z)) (l : List A) (w : A → ℝ) (Y : A → Mat (Fock Z)) (I : Finset ι) :=
  meanTrace (N * chain l w Y (D.dropOutside G V F I β t + M))

include h in
theorem path_disk (hv : D.Anchored G V F) (hG : G.Degree d) (hp : Packed G.near J)
    (hd : Disjoint B J) (hg : D.uniform γ) (hβ : 0 ≤ β) (hj : J ⊆ F) (hb : B ⊆ F)
    (hs : Small γ b C t d) (hm : Overlay D.label d M R₀)
    (hρ : 1 < ρ) (ht : ρ*|t| ≤ focusRadius d γ b)
    (hw : ∀ a ∈ l, 0 ≤ w a) (hl : (l.map w).sum = 1)
    (hy : ∀ a ∈ l, Priced D.label d (Y a) (p a)) (N : Mat (Fock Z)) :
    ‖mixed (fun I => D.pathTest G V F β t M N l w Y (B ∪ (J \ I))) J‖ ≤
      ‖N‖ * (l.map p).prod * Real.exp (2*J.card + F.card*(β*t^2*localLoss d γ b C) + R₀) *
        (2/ρ)^J.card := by
  let S := D.rotorSum h J t
  let H := D.orchard h J B F β t M
  let f (z : ι → ℂ) :=
    meanTrace (N * actBy (-(S z)) (chain l w (fun a => actBy (S z) (Y a)) (H z)))
  have hf : Along f := by
    intro z i
    have ht := D.rotor_diff h J t z i
    have hu := Passage.analytic (D.orchard_diff h J B F β t M z i) ht l w Y
    refine Differentiable.div_const ?_ _
    apply (traceLinearMap (Fock Z) ℂ ℂ).toContinuousLinearMap.differentiable.comp
    exact Differentiable.const_mul (((diff_exp.comp ht.neg).mul hu).mul
      (diff_exp.comp ht.neg.neg)) _
  have hh (z : ι → ℂ) (hz : ∀ i ∈ J, ‖z i‖ ≤ ρ) :
      ‖f z‖ ≤ ‖N‖ * (l.map p).prod *
        Real.exp (2*J.card + F.card*(β*t^2*localLoss d γ b C) + R₀) := by
    have ht' := (le_mul_of_one_le_left (abs_nonneg t) hρ.le).trans ht
    have hz' (i) (hi : i ∈ J) := (mul_le_mul_of_nonneg_right (hz i hi) (abs_nonneg t)).trans ht
    have he := (D.thaw_growth h hv hp hd hg ht' hβ hz' hj hb hG hs).add
      (Growth.norm (D.act_overlay h hv hG hp hz' hm))
    have hc := Passage.estimate he hw (D.tickets h hv hG hp hz' hy)
    rw [hl,one_mul] at hc
    have hr := act_bound (show ‖-(S z)‖ ≤ J.card by
      rw [norm_neg]; exact D.rotor_bound h hz') hc
    refine (mean_bound _).trans ((norm_mul_le ..).trans
      ((mul_le_mul_of_nonneg_left hr (norm_nonneg N)).trans_eq ?_))
    simp only [Real.exp_add]
    ring
  have hi := mixed_disk hf hρ J 0 (by simp) (fun z hz _ => hh z hz)
  have heq := mixed_congr (I:=J) (f:=fun U => f (mask U + 0))
    (g:=fun U => D.pathTest G V F β t M N l w Y (B ∪ (J \ U))) (by
      intro I hi
      simp only [add_zero,f,S,H,D.orchard_mask h hv hp hd hj hi,← Passage.transport,
        act_back,pathTest])
  rwa [heq] at hi

end Embed.Layout

end Exciton
