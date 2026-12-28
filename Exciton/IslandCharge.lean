module

public import Exciton.LayerAnalytic

/-! The number difference on one island vanishes throughout its ground multiplet. -/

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

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

def localQ (a : T) := D.sizeAt a false - D.sizeAt a true
def regionQ (s : Finset T) := ∑ a ∈ s, D.localQ a

omit [DecidableEq T] in
theorem q_total :
    D.regionQ univ = species (Magnet.mass Z) false - species (Magnet.mass Z) true := by
  simp only [regionQ,localQ,sum_sub_distrib,D.sizes]

omit [Fintype T] [DecidableEq T] in
theorem q_low (a : T) : D.localQ a * D.P a = 0 := by
  rw [localQ,← D.unit_proj,Matrix.mul_sum]
  exact sum_eq_zero fun i _ => by rw [Matrix.sub_mul,D.size_unit,D.size_unit,sub_self]

omit [Fintype T] [DecidableEq T] in
theorem q_proj (a c : T) : Commute (D.localQ a) (D.P c) :=
  (D.proj_size c a false).symm.sub_left (D.proj_size c a true).symm

omit [DecidableEq T] in
theorem q_energy (a : T) : Commute (D.localQ a) D.total :=
  Commute.sum_right _ _ _ fun c _ =>
    (D.energy_size c a false).symm.sub_left (D.energy_size c a true).symm

omit [Fintype T] [DecidableEq T] in
theorem q_source (a : T) (f : ℝ → ℝ → ℝ) : Commute (D.localQ a) (Thermal.source Z f) := by
  have hc (b : Bool) : Commute (D.sizeAt a b) (Thermal.source Z f) := by
    rw [← D.resident_matrix]
    show _ * _ = _ * _
    rw [Thermal.source,Defect.levels,Defect.levels,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp [mul_comm]
  exact (hc false).sub_left (hc true)

omit [Fintype T] [Fintype ι] in
theorem q_remote (hr : Routed D.label G g α) (ha : a ∉ G.ends i) :
    Commute (D.localQ a) (bundle α g 0 i) :=
  (D.remote_bundle hr ha _ _).sub_left (D.remote_bundle hr ha _ _)

omit [DecidableEq T] [Fintype ι] in
theorem q_bundle (α : R → ι) (g : Net Z R) (i : ι) :
    Commute (D.regionQ univ) (bundle α g 0 i) := by
  rw [D.q_total]
  have hh (x y : Z) (b : Bool) : Commute (species (Magnet.mass Z) b) (bondOp x y) := by
    have ht : Conserves Finset.card (singleHop x y) := fun _ _ => singleHop_preserves
    exact (counts_comm _ ((ht.cross (.one _)).add ((Conserves.one _).cross ht)) _).symm
  exact (comm_bundle (fun _ _ => hh _ _ false) (fun _ _ => hh _ _ false) _).sub_left
    (comm_bundle (fun _ _ => hh _ _ true) (fun _ _ => hh _ _ true) _)

end Layout

end Embed

end Exciton
