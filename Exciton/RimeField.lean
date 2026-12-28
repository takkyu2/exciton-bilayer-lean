module

public import Exciton.BathSite

/-! Additive shifts and on-site energies for finite alphabets. -/

@[expose] public section
noncomputable section
open Finset Function
namespace Exciton.Bath
set_option backward.isDefEq.respectTransparency false

variable {I T : Type} [DecidableEq I] [Fintype T] [Nonempty T]
    {p f g : (I → T) → ℝ} {i j : I} {x y : I → T} {a b : T} {d : ℝ}


variable {V : Type} [AddCommGroup V] [Fintype I]

def total (A : I → T → V) (x : I → T) := ∑ i, A i (x i)

omit [Nonempty T] [Fintype T] in
theorem total_change (A : I → T → V) (x : I → T) (i : I) (a : T) :
    total A (update x i a) = total A x + (A i a - A i (x i)) := by
  rw [total,total,← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ (fun j => A j (x j))
    (mem_univ i),update_self]
  have he : (∑ j ∈ univ.erase i, A j (update x i a j)) = ∑ j ∈ univ.erase i, A j (x j) :=
    sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [he]
  abel

omit [Nonempty T] [Fintype T] in
theorem total_switch (A : I → T → V) (x : I → T) (i : I) (a b : T) :
    total A (update x i a) = total A (update x i b) + (A i a - A i b) := by
  simpa only [update_idem,update_self] using total_change A (update x i b) i a

omit [Nonempty T] [Fintype T] in
theorem total_double (A : I → T → V) (x : I → T) (h : i ≠ j) (a b c : T) :
    total A (update (update x j c) i a) =
      total A (update x i b) + (A i a - A i b) + (A j c - A j (x j)) := by
  rw [update_comm h.symm,total_change,update_of_ne h.symm,total_switch A x i a b]

omit [Nonempty T] [Fintype T] [DecidableEq I] in
theorem total_linear {Z : Type} [AddCommGroup Z] [Module ℝ Z] [Module ℝ V]
    (L : V →ₗ[ℝ] Z) (A : I → T → V) :
    L ∘ total A = total (fun i a => L (A i a)) := by
  funext x
  simp only [comp_apply,total,map_sum]

end Exciton.Bath
