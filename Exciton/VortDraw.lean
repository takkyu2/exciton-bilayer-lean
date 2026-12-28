module

public import Exciton.VortFall

/-! One countable local factor as a positive mixture of ternary tests. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Filter
variable {U : Type} {B : ℕ} {D R : ℝ} {L : List (Packet N)} {f : Raw N → ℝ}
    {I : List (Point N)}


structure Draw (U : Type) where
  blank : U
  turn : Equiv.Perm U
  flip : turn blank = blank
  weight : U → ℝ
  pos : ∀ t, 0 < weight t
  unit : weight blank = 1
  even : ∀ t, weight (turn t) = weight t
  pay : U → ℝ
  room : ∀ S : Finset U, blank ∉ S → ∑ t ∈ S, weight t / exp (pay t) ≤ 2

theorem Draw.nonneg (d : Draw U) (g : U → ℝ)
    (hs : Summable (fun t => d.weight t * g t))
    (hz : 0 ≤ g d.blank)
    (ht : ∀ t, t ≠ d.blank → 0 ≤ g d.blank + exp (d.pay t)*(g t+g (d.turn t))) :
    0 ≤ ∑' t, d.weight t * g t := by
  classical
  let F t := d.weight t * g t
  let G t := F t + F (d.turn t)
  have h (t) (he : t ≠ d.blank) : -(d.weight t / exp (d.pay t)) * g d.blank ≤ G t := by
    rw [show G t = d.weight t * (g t+g (d.turn t)) by simp [G,F,d.even,mul_add]]
    have hh := mul_nonneg (div_pos (d.pos t) (exp_pos (d.pay t))).le (ht t he)
    rw [mul_add,← mul_assoc,div_mul_cancel₀ _ (exp_pos _).ne'] at hh
    linarith
  have he : Summable (F ∘ d.turn) := d.turn.summable_iff.mpr hs
  have hh : 0 ≤ ∑' t, G t := by
    apply ge_of_tendsto (show Summable G from hs.add he).hasSum
    filter_upwards [eventually_ge_atTop ({d.blank} : Finset U)] with S hS
    have hb : d.blank ∈ S := hS (mem_singleton_self _)
    rw [← add_sum_erase S _ hb]
    have hg : G d.blank = 2*g d.blank := by simp [G,F,d.flip,d.unit,two_mul]
    have hu := sum_le_sum (s:=S.erase d.blank) fun t ht => h t (mem_erase.mp ht).1
    rw [← sum_mul,sum_neg_distrib] at hu
    have hx := mul_le_mul_of_nonneg_right (d.room (S.erase d.blank) (notMem_erase _ _)) hz
    rw [hg]
    linarith only [hu,hx]
  change 0 ≤ ∑' t, (F t+(F ∘ d.turn) t) at hh
  rw [Summable.tsum_add hs he,Function.comp_def,d.turn.tsum_eq F] at hh
  exact nonneg_of_mul_nonneg_right (by rw [two_mul]; exact hh) (by norm_num : (0:ℝ)<2)

end Exciton.Boreas.Vortex
