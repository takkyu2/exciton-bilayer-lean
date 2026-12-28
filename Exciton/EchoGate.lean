module

public import Exciton.EchoLayer
public import Exciton.EchoDivide

/-! Exponential accuracy for the insertion of several separated or touching sites. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

open Expansion Census
variable {I : Type} [DecidableEq I] {J K S T : Finset I} {i : I}
    {G : I → Finset I} {W : Finset I → ℂ} {ε : ℝ} {D : ℕ}

open Filter Topology
variable {Y Y' : ℕ → Finset I → ℂ} {z w : ℂ}

variable {W' : Finset I → ℂ} {k : ℕ} {R : ℕ → I → Prop}

def gate (W : Finset I → ℂ) (J S : Finset I) := sumAt W (J ∪ S) / sumAt W S

theorem Local.gate_ne (h : Local G W D ε) (J S : Finset I) : gate W J S ≠ 0 :=
  div_ne_zero (h.never _) (h.never _)

theorem Local.pass (h : Local G W D ε) (hi : i ∉ J ∪ S) :
    gate W (insert i J) S = (1+share W {i} (J ∪ S)) * gate W J S := by
  rw [gate,insert_union,h.extend hi,gate,mul_div_assoc]

theorem gate_budget {n : ℕ} {r : ℝ} (hn : n ≤ 10) (hr : r ≤ 1/256)
    (hp : 0 ≤ r) (k : ℕ) : 4*(n:ℝ)*(fade k*r) ≤ 1/2 := by
  have hn' : (n:ℝ) ≤ 10 := by exact_mod_cast hn
  have hh := mul_le_mul (fade_le k) hr hp (by norm_num)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num : (0:ℝ) ≤ 4))
    hh (mul_nonneg (fade_nonneg _) hp) (by norm_num)).trans (by norm_num)

theorem Local.gates (h : Local G W D ε) (h' : Local G W' D ε)
    (he : ε*2^D ≤ 1/256) (hR : Buffer G R) (hw : alike W W' R)
    (hd : Disjoint J S) (ht : ∀ i ∈ J, R k i) (hc : J.card ≤ 10) :
    ‖gate W J S/gate W' J S-1‖ ≤ 4*(J.card:ℝ)*(fade k*(ε*2^D)) := by
  induction J using Finset.induction_on with
  | empty => simp [gate,h.never,h'.never]
  | @insert i J hi ih =>
    obtain ⟨hs,hd'⟩ := disjoint_insert_left.mp hd
    have hx : i ∉ J ∪ S := by simp [hi,hs]
    rw [card_insert_of_notMem hi] at hc
    have hc' : J.card ≤ 10 := by omega
    have hp := h.nonneg
    rw [h.pass hx,h'.pass hx,mul_div_mul_comm,card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one]
    refine tracked (divide_near ?_ (h'.share_single hx) (by linarith))
      (ih hd' (fun j hj => ht j (mem_insert_of_mem hj)) hc')
      ((gate_budget hc' he (by positivity) k).trans (by norm_num))
    have hh : ∀ j ∈ ({i} : Finset I), R k j := by simpa using ht i (mem_insert_self i J)
    exact (h.influence h' he hR hw (disjoint_singleton_left.mpr hx) hh).trans
      (mul_le_mul_of_nonneg_left (h.singleton i _) (fade_nonneg k))

end Knots

end Exciton
