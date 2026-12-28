module

public import Exciton.Slope
public import Exciton.Seam
public import Exciton.CellCuts

/-! Simultaneous twists in all directions, with independent layer angles. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak Torus Torus.Plateau
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h U β : ℝ} {z : Source}
variable {P : ι → ℕ} [∀ i, NeZero (P i)] {n k : ℕ}

def slab (P N : ι → ℕ) (e : Bond P N) := (cell P N e.1 e.2).val

def shift (k : ℕ) (r : ι → ℝ) (y : Point N) : ℝ :=
  ∑ i, if (y i).val ≤ k then r i else 0

theorem across {e : Bond P N} (hk : ∀ i, k < N i) (h : slab P N e ≠ k) (r : ι → ℝ) :
    shift k r (cell P N (tip e)) - shift k r (cell P N e.1) =
      seam (fun i => P i * N i) r e := by
  obtain ⟨x,i⟩ := e
  by_cases hb : P i ∣ (x i).val + 1
  · unfold shift
    rw [← sum_sub_distrib,sum_eq_single i]
    · rw [cell_succ,ite_eq_left hb]
      simp only [seam,wrap_iff x i hb]
      exact jump _ (hk i) h _
    · intro j _ hj
      simp only [cell_ne x hj,sub_self]
    simp
  rw [cell_tip,ite_eq_right hb,sub_self]
  exact (twist_off_aux x i hb r).symm
where
  twist_off_aux (x : Box P N) (i : ι) (hb : ¬P i ∣ (x i).val + 1) (r : ι → ℝ) :
      seam (fun i => P i * N i) r (x,i) = 0 :=
    ite_eq_right (fun he => hb (wrap x i he).1)

omit [Fintype ι] [DecidableEq ι] in
theorem seam_bound (S : ι → ℕ) {r : ι → ℝ} (hr : ∀ i, |r i| ≤ 1) (e : Edge S) :
    |seam S r e| ≤ 1 := by
  unfold seam
  split
  · exact hr _
  simp

theorem array_sections (a : ι) (ha : 2*p ≠ q) (h : ℝ) (hn : ∀ i, n ≤ N i) (r s : ι → ℝ) :
    Sections (pairing a ha N).pairs (array a p q N h) (links a ha N)
      (seam (fun i => period a q i * N i) r) (seam (fun i => period a q i * N i) s) n := by
  let c := cell (period a q) N
  refine ⟨slab (period a q) N,?_⟩
  intro k hk l hl
  let v (u : Mode (Box (period a q) N)) : ℂ :=
    ↑(if u.2 then -shift k s (c u.1) else shift k r (c u.1)) * Complex.I
  refine ⟨v,fun x b => ?_,?_⟩
  · simp [v,c,cell_mate]
  intro i _ hi
  have hm : ∀ j, k < N j := fun j => hk.trans_le (hn j)
  have he := mt (hl i) hi
  simp only [v,c,array,grid,Bool.false_eq_true,ite_false,ite_true,
    ← sub_mul,← Complex.ofReal_sub,neg_sub_neg,across hm he]
  rw [← neg_sub,across hm he]
  simp

theorem array_slope (a : ι) (ha : 2*p ≠ q) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale) (hb : 2000 ≤ β) (hz : Strip β z)
    (hn : ∀ i, n ≤ N i) {r s : ι → ℝ} (hr : ∀ i, |r i| ≤ 1) (hs : ∀ i, |s i| ≤ 1) :
    let d := (pairing a ha N).pairs
    let S := fun i => period a q i * N i
    ‖deriv (signal d (array a p q N h) (links a ha N) U (seam S r) (seam S s) β z 1) 0‖ ≤
      ‖partition (shifted d (bare a ha N h U) β z) β‖ * ((links a ha N).card / 4^n) :=
  (array_sections a ha h hn r s).slope (small_array a ha N hi hh hu)
    (fun i _ => seam_bound _ hr i) (fun i _ => seam_bound _ hs i) hb hz

end Exciton.Cold
