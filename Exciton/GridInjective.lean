module

public import Exciton.GridBounds

/-! No two vertices of a single half cell receive the same integer coordinates. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

variable {U w : ℝ} {e f : Twig d s r}

omit [NeZero s] [NeZero r] in
theorem not_root (h : Wide s r) (a : Arm d) (ht : 0 < t) : zero ≠ spine s r a t := by
  intro he
  have hx := taxi_zero.mpr he
  obtain ⟨ha,rfl⟩ := root_near h ht (hx.le.trans zero_le_one)
  rw [root_dist _ _ _ ha] at hx
  contradiction

omit [NeZero s] [NeZero r] in
theorem no_socket (h : Socket s r a t a' v) (he : spine s r a t = spine s r a' v) : False := by
  have hh := taxi_zero.mpr he
  rw [branch _ _ _ _ _ _ h] at hh
  contradiction

omit [NeZero s] [NeZero r] in
theorem spine_unique (h : Wide s r) (ht : 0 < t) (hv : 0 < v)
    (he : spine s r a t = spine s r a' v) : a=a' ∧ t=v := by
  have hf := taxi_zero.mpr he
  rcases spine_near h ht hv (hf.le.trans zero_le_one) with rfl|hh|hh
  · rw [spine_dist,abs_eq_zero,sub_eq_zero] at hf
    exact ⟨rfl,hf⟩
  · exact (no_socket hh he).elim
  · exact (no_socket hh he.symm).elim

omit [NeZero r] in
theorem leaf_spine (h : Wide s r) (ht : 0 < t) :
    budAt s r a (mark s j₀.val) ≠ spine s r a' t := by
  intro he
  have hh := taxi_zero.mpr he
  obtain ⟨rfl,rfl⟩ := pin_only h ht (hh.le.trans zero_le_one)
  rw [bud_dist] at hh
  contradiction

omit [NeZero r] in
theorem root_leaf (h : Wide s r) (a : Arm d) (l : Fin (2*r)) :
    zero ≠ budAt s r a (mark s l.val) :=
  fun he => (root_bud h a l).not_ge ((taxi_zero.mpr he).le.trans zero_le_one)

omit [NeZero r] in
theorem sites_unique (h : Wide s r) : Function.Injective (position (d:=d) (s:=s) (r:=r)) := by
  intro x y he
  rcases wood_cases x with rfl|⟨a,k,rfl⟩|⟨a,k,rfl⟩|⟨a,l,rfl⟩ <;>
    rcases wood_cases y with rfl|⟨a',k',rfl⟩|⟨a',k',rfl⟩|⟨a',l',rfl⟩ <;>
    simp only [position_root,position_above,position_pin,position_leaf] at he
  · rfl
  · exact (not_root h _ (by omega) he).elim
  · exact (not_root h _ (by omega) he).elim
  · exact (root_leaf h _ _ he).elim
  · exact (not_root h _ (by omega) he.symm).elim
  · obtain ⟨rfl,hh⟩ := spine_unique h (by omega) (by omega) he
    rw [show k=k' by omega]
  · have hh := (spine_unique h (by omega) (by omega) he).2
    omega
  · exact (leaf_spine h (by omega) he.symm).elim
  · exact (not_root h _ (by omega) he.symm).elim
  · have hh := (spine_unique h (by omega) (by omega) he).2
    omega
  · obtain ⟨rfl,hh⟩ := spine_unique h (by omega) (by omega) he
    rw [show k=k' by omega]
  · exact (leaf_spine h (by omega) he.symm).elim
  · exact (root_leaf h _ _ he.symm).elim
  · exact (leaf_spine h (by omega) he).elim
  · exact (leaf_spine h (by omega) he).elim
  obtain ⟨rfl,rfl⟩ := bud_near h ((taxi_zero.mpr he).le.trans zero_le_one)
  rfl

end Atlas

end Exciton
