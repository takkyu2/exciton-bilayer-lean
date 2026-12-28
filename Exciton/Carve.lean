module

public import Exciton.Region
public import Exciton.Layers

/-! Splitting the exact interacting generator on a level cut, including the two number sources. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {p : Bool}
    {K : Op (Mode X)} {z : Source} {β U : ℝ} {A B : E → ℝ} {w : ℂ} {l : E → ℂ}

def zone (V : X → Prop) (u : Mode X) := V u.1

def ClosedMates (d : Pairing X) (V : X → Prop) := ∀ x, V (d.mate x) ↔ V x

variable {V : X → Prop} {D : Op (Mode X)}

omit [Fintype X] [DecidableEq X] in
theorem ClosedMates.comp (h : ClosedMates d V) : ClosedMates d (fun x => ¬V x) :=
  fun x => not_congr (h x)

omit [Fintype X] [DecidableEq X] in
theorem ClosedMates.away (h : ClosedMates d V) (hx : V x) (hu : ¬zone V u) :
    Away d u x := by
  constructor
  · rintro rfl
    exact hu hx
  intro he
  rw [he] at hx
  exact hu ((h _).mp hx)

theorem silent_field (h : ClosedMates d V) (hx : V x) (hd : Silent (zone V) D)
    (b p : Bool) : bracket D (field d x b p) = 0 := by
  have hr (y : X) (hy : V y) : bracket D (raw d y b p) = 0 := hd (y,b) hy _
  unfold field
  split_ifs <;> simp [hr x hx,hr _ ((h x).mpr hx)]

theorem region_edge (h : ClosedMates d V) {i : E} (hx : V (g.dst i)) (hy : V (g.src i))
    (A B : E → ℝ) (w : ℂ) : Region (zone V) (edge d g A B w i) := by
  constructor
  · exact fun _ hu p => away_edge (h.away hx hu) (h.away hy hu) p A B w
  intro D hd
  simp [edge,pairLine,step,bracket_mul,silent_field h hx hd,silent_field h hy hd]

theorem region_interaction (h : ClosedMates d V) (hx : V x) :
    Region (zone V) (interaction d x) := by
  constructor
  · exact fun _ hu p => away_interaction (h.away hx hu) p
  intro D hd
  simp [interaction,step,bracket_mul,silent_field h hx hd]

omit [Fintype X] in
theorem couple_sum (d : Pairing X) (z : Source) (s : Space X) :
    couple z (qsum d s) = ∑ i ∈ s, couple z (ch d i) := by
  induction s using Finset.induction_on with
  | empty => simp [qsum]
  | @insert a s ha ih =>
    rw [qsum,sum_insert ha,couple_add,sum_insert ha,← ih]
    rfl

theorem apart_base (d : Pairing X) (β : ℝ) (z : Source) (S : Mode X → Prop) :
    Apart S (base d β z) := by
  have hc : source d z = meter (fun i => couple z (ch d i)) := by
    simp [source,meter,couple_sum]
  have hf : freeGen d = meter (fun i => -(cost d i.1:ℂ)) := by
    simp [freeGen,meter,energy]
  rw [base,shifted,hc,hf]
  exact (apart_meter _ _).add ((apart_meter _ _).real _)

theorem split_model (h : ClosedMates d V)
    (he : ∀ i ∈ Ω, l i ≠ 0 → (V (g.dst i) ↔ V (g.src i)))
    (U β : ℝ) (A B : E → ℝ) (w : ℂ) (z : Source) :
    Apart (zone V) (kernel d g Ω U A B w β z l) := by
  rw [kernel,model,base_plus,drive]
  refine (apart_base ..).add (.sub (.sum _ ?_) (.real (.sum _ ?_) _))
  · intro i hi
    by_cases hl : l i = 0
    · rw [hl,zero_smul]; exact .zero
    apply Apart.smul
    by_cases hx : V (g.dst i)
    · exact .left (region_edge h hx ((he i hi hl).mp hx) A B w)
    exact .right (region_edge h.comp hx ((not_congr (he i hi hl)).mp hx) A B w)
  intro x _
  by_cases hx : V x
  · exact .left (region_interaction h hx)
  exact .right (region_interaction h.comp hx)

theorem Layers.split {f : X → ℕ} {k : ℕ} (hf : Layers d g Ω f)
    (he : ∀ i, cutAt g f i = k → l i = 0)
    (U β : ℝ) (A B : E → ℝ) (w : ℂ) (z : Source) :
    Apart (fun u => f u.1 ≤ k) (kernel d g Ω U A B w β z l) :=
  split_model (V := fun x => f x ≤ k) (fun x => by simp only [hf.same]) (hf.fence he)
    U β A B w z

end Exciton.Cold
