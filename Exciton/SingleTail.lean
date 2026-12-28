module

public import Exciton.Petite
public import Exciton.Chemical

/-! An unpaired site has exactly one costly local level. All weak bonds incident to it are retained. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {v : Mode X} {u : Tilt}
    {β U μ t h : ℝ} {K : Op (Mode X)}


def firstMode (d : Pairing X) (x : X) : Mode X := (x,!d.dilute)
def nextMode (d : Pairing X) (x : X) : Mode X := (x,d.dilute)

omit [Fintype X] [DecidableEq X] in
theorem distinct_modes (d : Pairing X) (x : X) : firstMode d x ≠ nextMode d x := by
  simp [firstMode,nextMode]

theorem single_interaction (hx : d.mate x = x) :
    interaction d x = localPenalty (firstMode d x) (nextMode d x) := by
  have he := d.fixed x hx
  cases hh : d.dilute
  · rw [(show interaction d x = (1 - step d x x true) * step d x x false from
      (interaction_commute d x).eq)]
    simp only [step,field,hx,ite_true,raw,he,hh,firstMode,nextMode,localPenalty]
    change (1 - hollow (x,true)) * hollow (x,false) = filled (x,true) * hollow (x,false)
    rw [hollow_eq,sub_sub_cancel]
  simp [interaction,step,field,hx,raw,he,hh,firstMode,nextMode,localPenalty,hollow_eq,filled]

def siteTail (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ) (x : X) :=
  drive d g Ω U 0 0 0 1 + U • interaction d x

theorem single_residual (hx : d.mate x = x) (hd : Sparse g Ω 6)
    (hh : ∀ i ∈ Ω, |g.amp i| ≤ U/1000000000000000) (hu : 0 < U) :
    Petite (siteSet (firstMode d x) (nextMode d x)) (siteTail d g Ω U x) U := by
  intro K v hv p
  have hvx : v.1 = x := by rcases hv with rfl|rfl <;> rfl
  have hfar (y : X) (hy : y ≠ x) : Away d v y := by simp [Away,hvx,hx,hy]
  have hl : bracket (bit v p) (∑ i, interaction d i) = bracket (bit v p) (interaction d x) := by
    rw [map_sum,sum_eq_single x]
    · exact fun y _ hy => away_interaction (hfar y hy) p
    simp
  rw [siteTail,drive,map_add,map_sub,bracket_real,bracket_real,hl,sub_add_cancel,map_sum]
  let S := atEnds g Ω x
  have hi : S ⊆ Ω := filter_subset ..
  rw [← sum_subset hi (by
    intro i h hn
    simp only [S,atEnds,mem_filter,h,true_and,not_or] at hn
    rw [map_smul,away_edge (hfar _ hn.2) (hfar _ hn.1),smul_zero])]
  refine (Cost.sum S (g := fun _ => 768 * (U/1000000000000000)) ?_).mono ?_
  · intro i h
    simp only [Pi.one_apply,one_smul]
    have he := cost_edge K d g (A := 0) (B := 0) (w := 0) (i := i)
      (by simp) (by simp) (by simp)
    exact (he.commutator v p).mono (by linarith [hh i (hi h)])
  rw [sum_const,nsmul_eq_mul]
  have hc : (S.card:ℝ) ≤ 6 := by exact_mod_cast hd x
  nlinarith

end Exciton.Cold
