module

public import Exciton.MedialGraph

/-! Connectivity and a choice of two points in every orbit within four hops. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Medial

open Magnet Spread Cold Weak Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → ℕ} [∀ i, NeZero (S i)]
    {p m k : ℕ} {t U ρ ω : ℝ}

omit [Fintype ι] [∀ i, NeZero (S i)] in
theorem approach (z : Knot S p) (t : ℝ) :
    Walk (network S p t) 1 z (z.1,none) := by
  rcases z with ⟨x,_|j⟩
  · exact .stay ..
  exact .step ⟨(x,j,false),.inr ⟨rfl,rfl⟩⟩ (.stay 0 _)

omit [Fintype ι] [∀ i, NeZero (S i)] in
theorem departure (z : Knot S p) (t : ℝ) (j : ι × Fin p) :
    Walk (network S p t) 2 z (z.1,some j) :=
  (approach z t).join (approach (z.1,some j) t).rev

omit [Fintype ι] [∀ i, NeZero (S i)] in
theorem traverse (x : Point S) (t : ℝ) (j : ι × Fin p) :
    Walk (network S p t) 2 (x,none) (tip (x,j.1),none) :=
  .step ⟨(x,j,false),.inl ⟨rfl,rfl⟩⟩ (.step ⟨(x,j,true),.inr ⟨rfl,rfl⟩⟩ (.stay 0 _))

omit [Fintype ι] [∀ i, NeZero (S i)] in
theorem across (z : Knot S p) (t : ℝ) (j : ι × Fin p) :
    Walk (network S p t) 4 z (tip (z.1,j.1),some j) :=
  ((approach z t).join (traverse z.1 t j)).join (approach (tip (z.1,j.1),some j) t).rev

omit [Fintype ι] [∀ i, NeZero (S i)] in
theorem convert_walk (a : Fin p) (t : ℝ) {x y : Point S}
    (h : Walk (grid (0:Edge S → ℝ)) k x y) :
    Walk (network S p t) (2*k) (x,none) (y,none) := by
  induction h with
  | stay => exact .stay ..
  | @step k x z u he h ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    obtain ⟨⟨s,i⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := he
    · exact (traverse s t (i,a)).join ih
    exact (traverse s t (i,a)).rev.join ih

theorem connected_net (hp : 0 < p) (ht : 0 < t) (hu : 0 < U) :
    Connected (network S p t) U := by
  refine ⟨proper_net t,fun _ => ht,?_,hu⟩
  intro x y
  exact ⟨_,((approach x t).join (convert_walk ⟨0,hp⟩ t (shortest 0 x.1 y.1))).join
    (approach y t).rev⟩

end Medial

end Exciton
