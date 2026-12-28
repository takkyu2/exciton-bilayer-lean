module

public import Exciton.FrozenLevel

/-! Every prescribed local low-band configuration carries positive canonical weight, uniformly on a bounded set of isolated islands. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {Q : Mat (Fock Z)}

omit [Fintype T] in
theorem held_units (h : ∀ a ∈ s, D.still M a) (u : D.Config)
    (hn : ∀ n, Commute (sectionAt Z n n) (D.units s u u)) :
    D.Held M (D.units s u u) s := by
  refine ⟨⟨?_,D.units_mul s u u u⟩,D.units_comm u u (fun a ha => h a ha _ _),hn,
    fun a ha => D.apart_unit ha u u⟩
  exact D.units_star s u u

theorem hold_config (h : ∀ a ∈ s, D.still M a) (u : D.Config) :
    D.Held M (D.units s u u) s :=
  D.held_units h u fun n => D.units_comm u u fun a _ => D.diag_section a _ n

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem fixed_levels [Nonempty T]
    (ht : ∀ a ∈ s, D.still (D.thermal (bundle α g 0) β t) a)
    (hs : 2*(p*K)*s.card ≤ Fintype.card T)
    (hc : affordable p K d γ b β t (s.card*(K+1))) (u : D.Config) :
    D.ample g α m p K d γ b β t (D.units s u u) (s.card*(K+1)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [D.units_empty,ample,partAt,budgetFloor,quota,packet]
  | @insert a s ha ih =>
    have hh (c) (he : c ∈ s) := ht c (mem_insert_of_mem he)
    have he := card_insert_of_notMem ha
    have hl : s.card ≤ (insert a s).card := by omega
    have hp := ih hh ((Nat.mul_le_mul_left _ hl).trans hs)
      (hc.mono q.temp q.gap.1 (Nat.mul_le_mul_right _ hl))
    have he' : (insert a s).card*(K+1) = s.card*(K+1)+1+K := by rw [he,add_mul,one_mul]; omega
    rw [D.units_add ha,(D.apart_unit ha u u _ _).eq,he']
    apply q.force_level (D.hold_config hh u) ha (ht a (mem_insert_self ..)) hs _ hp (u a)
    rwa [he'] at hc

end Budget
end Layout

end Embed

end Exciton
