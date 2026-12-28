module

public import Exciton.BeatSeries
public import Exciton.BeatLimit
public import Exciton.DeskCut
public import Exciton.DeskTilt

/-! Partition of a finite product formula into independent register histories at fixed clock selection. -/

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

variable (D : ∀ i, Mat (X i)) (W : E → ∀ i, Mat (X i)) (c : E → ℂ)
abbrev Beats (E : Type) (n : ℕ) := Fin n × E

omit [Fintype A] [DecidableEq A] in
theorem tensored (L : List A) (A₀ : A → ∀ i, Mat (X i)) :
    (L.map (fun i => tensor (A₀ i))).prod =
    tensor (fun j => (L.map (fun i => A₀ i j)).prod) := by
  induction L with
  | nil => simp [tensor_one]
  | cons i L ih =>
    rw [List.map_cons,List.prod_cons,ih,tensor_mul]
    simp

def stepAt (S : Finset (Beats E n)) (p : Beats E n) (i : I) :=
  pick S (fun q => W q.2 i) p * exp (stride E n • D i)

def programAt (l : List E) (S : Finset (Beats E n)) (i : I) :=
  ((rounds l n).map (fun p => stepAt D W S p i)).prod

theorem local_step (S : Finset (Beats E n)) (p : Beats E n) :
    pick S (fun q => tensor (W q.2)) p * exp (stride E n • sumLocal D) =
    tensor (stepAt D W S p) := by
  have ht : pick S (fun q => tensor (W q.2)) p = tensor (fun i => pick S (fun q => W q.2 i) p) := by
    by_cases hp : p ∈ S <;> simp [pick,hp,tensor_one]
  rw [ht,← sum_scale,exp_sumLocal,tensor_mul]
  rfl

def factorAt (n : ℕ) (p : Beats E n) := (dt n:ℂ)*c p.2

def bill (S : Finset (Beats E n)) := ∏ p ∈ S, factorAt c n p

def evaluated (l : List E) (n : ℕ) :=
  ∑ S : Finset (Beats E n), bill c S • tensor (programAt D W l S)

theorem product_expansion (hl : Whole l) (n : ℕ) :
    rotation (sumLocal D) (fun e => c e • tensor (W e)) l (dt n) ^ n =
    evaluated D W c l n := by
  have ho := rounds_full hl n
  rw [rotation,← rounds_mul]
  simp only [beat,smul_smul,← Complex.coe_smul (dt n) (c _ • _)]
  have ht := unroll (fun p : Beats E n => factorAt c n p • tensor (W p.2))
    (fun _ => exp (stride E n • sumLocal D)) ho.once
  rw [ho.full,powerset_univ] at ht
  refine ht.trans ?_
  refine sum_congr rfl ?_
  intro S _
  rw [separate_scale S (fun p => tensor (W p.2)) _ (factorAt c n) ho]
  simp only [local_step,tensored,bill]
  rfl

end Clockwork

end Exciton
