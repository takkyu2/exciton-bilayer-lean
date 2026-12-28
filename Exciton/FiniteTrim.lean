module

public import Exciton.FinitePath

/-! Contract repeated labels and remove loops from a microscopic walk. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Layout
variable {T Z R : Type} [DecidableEq T] {g : Net Z R} {a c l : T}
    {r : T → T → Prop} {s : Finset T} {n : ℕ}

theorem Layout.Route.prefix (h : Route r a c s n) (hl : l ∈ insert c s) :
    ∃ t k, k ≤ n ∧ Route r a l t k := by
  induction h with
  | direct he hn =>
    simp only [mem_insert,notMem_empty,or_false] at hl
    subst l
    exact ⟨_,_,le_rfl,.direct he hn⟩
  | extend h he hc ih =>
    rcases mem_insert.mp hl with rfl|hl
    · exact ⟨_,_,le_rfl,.extend h he hc⟩
    obtain ⟨t,k,hk,hp⟩ := ih hl
    exact ⟨_,_,Nat.le_succ_of_le hk,hp⟩

theorem Layout.Route.project {x y : Z} (h : Spread.Walk g n x y)
    (π : Z → T) (hg : ∀ {x y}, Spread.nextTo g x y → π x ≠ π y → r (π x) (π y))
    (hne : π y ≠ π x) : ∃ s k, k ≤ n ∧ Route r (π y) (π x) s k := by
  induction h with
  | stay => exact (hne rfl).elim
  | @step n x z u he h ih =>
    by_cases hz : π u = π z
    · exact ⟨_,1,by omega,.direct (hz.symm ▸ (hg he.rev (hz ▸ hne))) hne⟩
    obtain ⟨s,k,hk,hp⟩ := ih hz
    by_cases hx : π x ∈ insert (π z) s
    · obtain ⟨_,_,hh,ht⟩ := hp.prefix hx
      exact ⟨_,_,by omega,ht⟩
    exact ⟨_,_,Nat.succ_le_succ hk,.extend hp (hg he.rev (by
      intro hz
      exact hx (mem_insert.mpr (Or.inl hz.symm)))) (by simp [hne.symm,hx])⟩

end Embed

end Exciton
