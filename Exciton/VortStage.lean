module

public import Exciton.VortEdge

/-! A dyadic transport centered on the source until the last move to a common square. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {a k : ι} {q : Faces N} {b b' : ι → Point N → ℝ} {w : ℕ}


def width (t : ℕ) := 2^t - 1
def pivot (o y : Point N) (n t : ℕ) := if t ≤ n then y else o

def stage (i j : ι) (o y : Point N) (n t : ℕ) : Edges N :=
  bridge i j (if t < n then y else o) (2*2^t) y (width t) (pivot o y n (t+1)) (width (t+1))

def source (i j : ι) (o y : Point N) (n : ℕ) : Edges N :=
  ∑ t ∈ range (n+1), stage i j o y n t

theorem width_add (t : ℕ) : width t+1 = 2^t := Nat.sub_add_cancel (one_le_pow₀ (by decide))

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem stage_support (hy : distance o y ≤ 2^n) (ht : t ≤ n) :
    distance (if t < n then y else o) y + width t ≤ 2*2^t ∧
    distance (if t < n then y else o) (pivot o y n (t+1)) + width (t+1) ≤ 2*2^t := by
  have hr := width_add t
  have hs := width_add (t+1)
  rw [pow_succ] at hs
  by_cases h : t < n
  · simp only [h,ite_true,pivot,show t+1 ≤ n from h,distance_same]
    omega
  have he : t = n := by omega
  subst t
  simp only [lt_self_iff_false,ite_false,pivot,not_le.mpr (Nat.lt_succ_self n),distance_same]
  omega

omit [Fintype ι] in
theorem stage_curl (h : Twin i j) (o y x : Point N) (ht : t ≤ n) :
    rcurl (stage i j o y n t) x i j =
    profile i j (pivot o y n t) (width t) x -
    profile i j (pivot o y n (t+1)) (width (t+1)) x := by
  rw [stage,bridge_curl h.ne,show pivot o y n t = y by simp [pivot,ht]]

theorem stage_cost (h : Twin i j) (hd : Fintype.card ι = 2) (hf : fits N (2^n))
    (hy : distance o y ≤ 2^n) (ht : t ≤ n) : cost (stage i j o y n t) univ ≤ 5000 := by
  have hr := width_add t
  have hs := width_add (t+1)
  rw [pow_succ] at hs
  have he : 2^t ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) ht
  exact bridge_cost h hd (by positivity : 0 < (2:ℕ)^t) hr.ge (by omega)
    (by have := hf j; omega) (by have := hf i; omega) (stage_support hy ht).1 (stage_support hy ht).2

theorem stage_box (h : Twin i j) (hd : Fintype.card ι = 2) (hy : distance o y ≤ 2^n)
    (ht : t ≤ n) (k : ι) : boxed o (10*2^n) (stage i j o y n t k) := by
  intro x a hx
  have hu := stage_support hy ht
  refine (bridge_box h hu.1 hu.2 k).ball (by omega) ?_
  by_contra! hl
  have he : 2^t ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) ht
  have ha : distance o (if t < n then y else o) ≤ 2^n := by split; exact hy; simp
  have hp : 0 < (2:ℕ)^n := by positivity
  have hg := (mem_filter.mp (axis_band (tri o (if t < n then y else o) x) a)).2
  omega

end Exciton.Boreas.Vortex
