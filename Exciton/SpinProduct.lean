module

public import Exciton.SiteForm
public import Exciton.LocalTrace

/-! Products of the common matrix units over arbitrary subsets of islands. -/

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

abbrev Config := (a : T) → D.Spin a
variable {s : Finset T}

def units (s : Finset T) (u v : D.Config) :=
  s.noncommProd (fun a => D.unit a (u a) (v a))
    (fun _ _ _ _ h => D.unit_commute h _ _ _ _)

omit [Fintype T] [DecidableEq T] in
theorem units_empty (u v : D.Config) : D.units ∅ u v = 1 :=
  noncommProd_empty _ _

omit [Fintype T] in
theorem units_add (ha : a ∉ s) (u v : D.Config) :
    D.units (insert a s) u v = D.unit a (u a) (v a) * D.units s u v :=
  noncommProd_insert_of_notMem s a _ _ ha

omit [Fintype T] in
theorem units_at (ha : a ∈ s) (u v : D.Config) :
    D.units s u v = D.unit a (u a) (v a) * D.units (s.erase a) u v := by
  simpa only [insert_erase ha] using D.units_add (notMem_erase a s) u v

omit [Fintype T] [DecidableEq T] in
theorem units_comm {M : Mat (Fock Z)} (u v : D.Config)
    (h : ∀ a ∈ s, Commute M (D.unit a (u a) (v a))) : Commute M (D.units s u v) :=
  noncommProd_induction s _ _ (Commute M) (fun _ _ h k => h.mul_right k) (.one_right _) h

omit [Fintype T] [DecidableEq T] in
theorem apart_unit (ha : a ∉ s) (u v : D.Config) (i j : D.Spin a) :
    Commute (D.unit a i j) (D.units s u v) :=
  D.units_comm u v fun c h => D.unit_commute (show a ≠ c from fun he => ha (he.symm ▸ h)) _ _ _ _

omit [Fintype T] in
theorem units_star (s : Finset T) (u v : D.Config) : (D.units s u v)ᴴ = D.units s v u := by
  induction s using Finset.induction_on with
  | empty => rw [D.units_empty,D.units_empty,conjTranspose_one]
  | @insert a s ha ih =>
    rw [D.units_add ha,D.units_add ha,conjTranspose_mul,ih,D.unit_star,
      (D.apart_unit ha v u _ _).eq]

end Layout


end Embed

end Exciton
