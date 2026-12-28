module

public import Exciton.CellCuts

/-! For either charge sign, one orbital of cost one in each cell on either side of half filling. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak Torus Torus.Plateau
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h U β : ℝ} {z : Source}

theorem first_and_single (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q) (y : Point N) :
    let d := pairing a ha N
    let c := cell (period a q) N
    (∃ x ∈ d.start, c x = y) ∧ (∃ x, d.opposite x = x ∧ c x = y) := by
  let d := pairing a ha N
  let v := fun x : Box (period a q) N => (within (period a q) N x a).val
  have hv (j : ℕ) (hj : j < 2*q) :
      ∃ x, v x = j ∧ cell (period a q) N x = y := by
    obtain ⟨x,hx⟩ := (within_axis a q N).2 (↑j,y)
    obtain ⟨he,hc⟩ := Prod.mk.inj hx
    exact ⟨x,by unfold v; rw [he,ZMod.val_natCast_of_lt (by rw [period_axis]; exact hj)],hc⟩
  have hpos := count_pos hp hpq
  have hlt := count_lt ha
  constructor
  · obtain ⟨x,hx,hy⟩ := hv 0 (by omega)
    exact ⟨x,(start_iff a x).mpr ⟨rfl,show v x < _ by omega,show v x % 2 = _ by omega⟩,hy⟩
  obtain ⟨x,hx,hy⟩ := hv (2*count p q) (by omega)
  refine ⟨x,?_,hy⟩
  rcases d.classify x with h|⟨w,hw,rfl⟩|h
  · have he : v x < 2*count p q := ((start_iff a x).mp h).2.1
    omega
  · have he : v w < 2*count p q := ((start_iff a w).mp hw).2.1
    have he' : v w % 2 = 0 := ((start_iff a w).mp hw).2.2
    change (within (period a q) N (tip (w,a)) a).val = _ at hx
    rw [internal_value,tip_dir,Plane.plus_one_val] at hx
    unfold v at he he'
    split at hx <;> omega
  exact h.1

theorem cell_mode (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q) (y : Point N) (s : Bool) :
    let d := (pairing a ha N).pairs
    ∃ x, cell (period a q) N x = y ∧ d.high x = s ∧ cost d x = 1 := by
  let m := pairing a ha N
  let d := m.pairs
  obtain ⟨⟨x,hx,hc⟩,⟨u,hu,hc'⟩⟩ := first_and_single a hp hpq ha y
  change ∃ w, cell (period a q) N w = y ∧ d.high w = s ∧ cost d w = 1
  by_cases he : s = d.dilute
  · have ht : d.mate u = u := hu
    exact ⟨u,hc',(d.fixed u ht).trans he.symm,by simp [cost,ht]⟩
  have ht (w) (hw : d.high w = s) : cost d w = 1 := by simp [cost,hw,he]
  cases s
  · have h : d.high x = false := (Matching.first hx).2.1
    exact ⟨x,hc,h,ht _ h⟩
  have h : d.high (m.next x) = true := (Matching.second hx).2
  refine ⟨m.next x,?_,h,ht _ h⟩
  have hm : d.mate x = m.next x := (Matching.first hx).1
  rw [← hm]
  exact (cell_mate a ha x).trans hc

end Exciton.Cold
