module

public import Exciton.PulseWait
public import Exciton.ProductLimit
public import Exciton.DeskHeat

/-! Ordered repetitions use distinct clocks while allowing repeated physical edges. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Clockwork

open Coupled Desk Filter Topology
variable {E A I : Type} [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {k n m : ℕ} {s t : ℝ} {l : List E} {L : List A}

def rounds (l : List E) (n : ℕ) := (List.finRange n) ×ˢ l

omit [Fintype E] [DecidableEq E] in
theorem rounds_full (hl : Whole l) (n : ℕ) : Whole (rounds l n) := by
  exact ⟨(whole_order n).once.product hl.once,
    fun i => List.mem_product.mpr ⟨(whole_order n).all i.1,hl.all i.2⟩⟩

omit [Fintype E] [DecidableEq E] in
theorem rounds_mul {R : Type} [Monoid R] (l : List E) (n : ℕ) (f : E → R) :
    ((rounds l n).map (fun p => f p.2)).prod = (l.map f).prod ^ n := by
  suffices ∀ u : List (Fin n), ((u ×ˢ l).map (fun p => f p.2)).prod =
      (l.map f).prod ^ u.length by simpa [rounds] using this (List.finRange n)
  intro u
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.product_cons,List.map_append,List.prod_append,ih,List.length_cons,pow_succ']
    simp [List.map_map,Function.comp_def]

def stride (E : Type) [Fintype E] (n : ℕ) := dt n * (Fintype.card E:ℝ)⁻¹

theorem round_duration [Nonempty E] (hl : Whole l) (hn : 0 < n) :
    ((rounds l n).map (fun _ => stride E n)).sum = 1 := by
  rw [(rounds_full hl n).sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,stride,dt]
  have he : (0:ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

theorem stride_nonneg (E : Type) [Fintype E] (n : ℕ) : 0 ≤ stride E n := by
  unfold stride dt
  positivity

end Clockwork

end Exciton
