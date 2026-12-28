module

public import Exciton.TreeNet

/-! Every stem, subdivision and leaf reaches the root along a positive hopping path. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual Spread
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    {t U a b : ℝ}

namespace Tree
variable (S : Tree T K) {i j : T} {l : K} {p q : Option T} {v : Node T K → ℂ}


omit [Fintype T] [Fintype K] [DecidableEq T] [DecidableEq K] in
theorem trace_root (t : ℝ) (p : Option T) :
    ∃ k, Walk (S.net t) k (stem p) (stem none) := by
  suffices ∀ n, ∀ q, S.height q ≤ n → ∃ k, Walk (S.net t) k (stem q) (stem none) from
    this _ _ le_rfl
  intro n
  induction n with
  | zero =>
    rintro (_|j) hj
    · exact ⟨0,.stay ..⟩
    rw [S.climbs] at hj
    omega
  | succ n ih =>
    rintro (_|j) hj
    · exact ⟨0,.stay ..⟩
    obtain ⟨k,hk⟩ := ih (S.parent j) (by rw [S.climbs] at hj; omega)
    exact ⟨k+1+1,.step (z:=joint j) ⟨.inl j,.inl ⟨rfl,rfl⟩⟩
      (.step ⟨.inr (.inl j),.inr ⟨rfl,rfl⟩⟩ hk)⟩

omit [Fintype T] [Fintype K] [DecidableEq T] [DecidableEq K] in
theorem route (t : ℝ) (x : Node T K) : ∃ k, Walk (S.net t) k x (stem none) := by
  have he (i : T) : ∃ k, Walk (S.net t) k (joint i) (stem none) := by
    obtain ⟨k,hk⟩ := S.trace_root t (S.parent i)
    exact ⟨k+1,.step ⟨.inr (.inl i),.inr ⟨rfl,rfl⟩⟩ hk⟩
  rcases x with (p|l)|i
  · exact S.trace_root t p
  · obtain ⟨k,hk⟩ := he (S.pin l)
    exact ⟨k+1,.step ⟨.inr (.inr l),.inl ⟨rfl,rfl⟩⟩ hk⟩
  exact he i

omit [Fintype T] [Fintype K] [DecidableEq T] [DecidableEq K] in
theorem connected (ht : 0 < t) (hu : 0 < U) : Connected (S.net t) U := by
  refine ⟨S.proper t,fun _ => ht,?_,hu⟩
  intro x y
  obtain ⟨i,hi⟩ := S.route t x
  obtain ⟨j,hj⟩ := S.route t y
  exact ⟨_,hi.join hj.rev⟩

end Tree

end Grove

end Exciton
