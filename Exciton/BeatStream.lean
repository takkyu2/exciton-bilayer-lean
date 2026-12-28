module

public import Exciton.BeatRead

/-! Only selected events with an audible endpoint enter the local angular error. -/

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


variable (l : List E) (a : Option Letter) (f : E → Option Letter)
    (S : Finset (Beats E n))

def whenPicked (p : Beats E n) := if p ∈ S then f p.2 else none

def stream := (a,0) :: (rounds l n).map (fun p => (whenPicked f S p,stride E n))

theorem stream_valid : ∀ x ∈ stream l a f S, 0 ≤ x.2 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact le_rfl
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
  exact stride_nonneg E n

theorem stream_duration [Nonempty E] (hl : Whole l) (hn : 0 < n) :
    durationOf (stream l a f S) = 1 := by
  simpa [durationOf,stream,List.map_map,Function.comp_def] using round_duration hl hn

theorem stream_mass (hl : Whole l) (v κ : ℝ) (z : ℂ) :
    codename v κ z (stream l a f S) =
    nameOf v κ z a * ∏ p ∈ S, nameOf v κ z (f p.2) := by
  simp only [codename,stream,List.map_cons,List.prod_cons,List.map_map,Function.comp_def]
  rw [(rounds_full hl n).prod]
  congr 1
  rw [← prod_filter_of_ne (s:=univ) (p:=fun p => p ∈ S)]
  · simp +contextual [whenPicked]
  · intro p _ hp
    by_contra hn
    simp [whenPicked,hn,nameOf] at hp

theorem stream_count (hl : Whole l) :
    tickCount (stream l a f S) =
    effort a + ∑ p ∈ S, effort (f p.2) := by
  simp only [tickCount,stream,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
  rw [(rounds_full hl n).sum]
  congr 1
  rw [← sum_filter_of_ne (s:=univ) (p:=fun p => p ∈ S)]
  · simp +contextual [whenPicked]
  · intro p _ hp
    by_contra hn
    simp [whenPicked,hn,effort] at hp

theorem stream_action (J : Mat (Pair k)) (κ : ℝ) :
    action J κ (stream l a f S) = silent k κ a *
      ((rounds l n).map (fun p => pick S (fun i => silent k κ (f i.2)) p *
        exp (stride E n • J))).prod := by
  simp only [action,stream,List.map_cons,List.prod_cons,List.map_map,Function.comp_def,
    evol,zero_smul,exp_zero,mul_one,Complex.coe_smul]
  congr 2
  apply List.map_congr_left
  intro p _
  by_cases hp : p ∈ S <;> simp [whenPicked,pick,hp,silent]

end Clockwork

end Exciton
