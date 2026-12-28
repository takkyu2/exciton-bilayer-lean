module

public import Exciton.SecondLocal
public import Exciton.RemoteCount

/-! Quasi-locality and exact conservation of every unperturbed energy by the quadratic operator. -/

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

omit [Fintype T] [Fintype ι] in
theorem remote_bundle (h : Routed D.label G g α) (hn : a ∉ G.ends i)
    (K : Mat (Fock (D.piece a).X)) (θ : R → ℝ) :
    Commute (ship (D.piece a).injective K) (bundle α g θ i) := by
  have ht (z : Z) (hz : D.label z ∈ G.ends i) (x : (D.piece a).X) : (D.piece a).p x ≠ z := by
    rintro rfl
    exact hn (D.label_p a x ▸ hz)
  apply comm_bundle
  · intro r hr
    exact bond_remote _ (ht _ (h.at_ends hr).1) (ht _ (h.at_ends hr).2) _
  intro r hr
  exact bond_remote _ (ht _ (h.at_ends hr).2) (ht _ (h.at_ends hr).1) _

omit [Fintype ι] in
theorem remote_second (h : Routed D.label G g α) (hn : a ∉ G.ends i)
    (K : Mat (Fock (D.piece a).X)) (θ : R → ℝ) :
    Commute (ship (D.piece a).injective K) (D.second G (bundle α g θ) i) := by
  refine D.second_comm _ _ _ ?_ (D.remote_bundle h hn K θ)
  rw [Links.ends,mem_insert,mem_singleton,not_or] at hn
  exact (D.remote_energy hn.1 K).add_right (D.remote_energy hn.2 K)

omit [Fintype ι] in
theorem energy_second (h : Routed D.label G g α) (a : T) (i : ι) (θ : R → ℝ) :
    Commute (D.A a) (D.second G (bundle α g θ) i) := by
  by_cases ha : a ∈ G.ends i
  · have hz : D.A a * D.second G (bundle α g θ) i = 0 := by
      rw [← D.second_incident ha,← Matrix.mul_assoc,(D.base a).well.low,Matrix.zero_mul]
    have he := congrArg Matrix.conjTranspose hz
    rw [conjTranspose_mul,(D.second_self G (bundle_adj _ _ _) _).eq,
      (D.base a).well.adj.eq,conjTranspose_zero] at he
    exact hz.trans he.symm
  unfold A Island.localH
  rw [← ship_isolated (D.piece a).injective]
  exact D.remote_second h ha _ _

end Layout


end Embed

end Exciton
