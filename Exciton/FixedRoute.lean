module

public import Exciton.FieldRates
public import Exciton.Protection

/-! A simple ground level along the entire interchange of particle potentials. -/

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


structure Slow (g : Net X E) (Ω : Finset E) (U : ℝ) : Prop where
  degree : Sparse g Ω 6
  hop : ∀ i ∈ Ω, |g.amp i| ≤ U/1000000000000000
  pos : 0 < U
  tiny : U ≤ scale

omit [Fintype X] in
theorem Slow.small (h : Slow g Ω U) : Small g Ω U := by
  refine ⟨h.degree,fun i hi => (h.hop i hi).trans ?_,by rw [abs_of_pos h.pos]; exact h.tiny⟩
  linarith [h.tiny,h.pos]

def route (d : Pairing X) (g : Net X E) (Ω : Finset E) (U μ t : ℝ) :=
  accelerate U • chemical d (model d g Ω U 0 0 0 1) (t • swing d U μ)

theorem route_symm (d : Pairing X) (g : Net X E) (Ω : Finset E) (U μ t a : ℝ) :
    (route d g Ω U μ t+a • 1)ᵀ = route d g Ω U μ t+a • 1 := by
  simp [route,chemical,source,model,freeGen,drive,Matrix.transpose_sum,edge_turn,interaction_turn]

theorem route_herm (d : Pairing X) (g : Net X E) (Ω : Finset E) (U μ t : ℝ) :
    (-route d g Ω U μ t).IsHermitian :=
  ((chemical_hermitian (model_adj ..) d _).smul (by simp [IsSelfAdjoint])).neg

theorem route_eq (d : Pairing X) (g : Net X E) (Ω : Finset E) (U μ t : ℝ) :
    route d g Ω U μ t = accelerate U • (base d 1 (atReal (t • swing d U μ)) +
      drive d g Ω U 0 0 0 1) := by
  simp only [route,chemical,model,base,shifted,inv_one,one_smul,add_right_comm]

theorem Slow.singleton (h : Slow g Ω U) (hx : d.mate x = x)
    (hm : |μ| ≤ 3*U/8) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Raised (route d g Ω U μ t) (firstMode d x) (nextMode d x) := by
  let u := t • swing d U μ
  have hr := single_rates hx h.tiny h.pos hm ht
  have ht' := tuned_both (base_tune d u (firstMode d x)) (base_tune d u (nextMode d x))
    (base_transpose ..)
  have hh := ht'.excited (distinct_modes d x) (single_residual hx h.degree h.hop h.pos)
    h.pos hr.1 hr.2.1 hr.2.2
  rw [siteTail,single_interaction hx,← add_assoc,sub_add_eq_add_sub,sub_add_cancel] at hh
  rw [route_eq]; exact hh

theorem Slow.dimer (h : Slow g Ω U) (hx : d.mate v.1 ≠ v.1)
    (hm : |μ| ≤ 3*U/8) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Light (route d g Ω U μ t) (· = v) (bit v true) := by
  let u := t • swing d U μ
  have hr := dimer_rate hx h.tiny h.pos hm ht
  rw [route_eq]
  refine (base_tune d u v).light h.pos ?_ (Graded.bit (S := (· = v)) rfl true)
    ((Cost.bit ..).mono (by norm_num)) ?_
  · have hu := h.tiny
    unfold scale at hu; linarith
  exact (h.small.mild (within_zero Ω) d _ _ _).mono (by linarith)

theorem Slow.secure (h : Slow g Ω U) (d : Pairing X)
    (hm : |μ| ≤ 3*U/8) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Protected (route d g Ω U μ t) := by
  rintro a ⟨x,b⟩
  by_cases hx : d.mate x = x
  · have hr := (h.singleton hx hm ht).offset a
    by_cases hb : b = d.dilute
    · subst b
      exact (hr.turn (distinct_modes d x)).covered (distinct_modes d x).symm (route_symm ..)
    have he : b = !d.dilute := by cases b <;> cases e : d.dilute <;> simp_all
    rw [he]
    exact hr.covered (distinct_modes d x) (route_symm ..)
  exact line_covered ((h.dimer (v := (x,b)) hx hm ht).offset a) (route_symm ..)

end Exciton.Cold
