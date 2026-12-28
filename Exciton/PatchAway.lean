module

public import Exciton.OutsideSource
public import Exciton.IdleMass

/-! Removing a finite collection of islands and all incident edges. -/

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

def incident (G : Links T ι) (s : Finset T) :=
  univ.filter fun i => ∃ a ∈ s, a ∈ G.ends i

omit [DecidableEq ι] [Fintype T] in
theorem in_incident : i ∈ incident G s ↔ ∃ a ∈ s, a ∈ G.ends i := by
  simp [incident]

def patch (G : Links T ι) (s : Finset T) (V : ι → Mat (Fock Z)) (t : ℝ) :=
  (∑ a ∈ s, D.A a) + t • ∑ i ∈ incident G s, V i

def exterior (G : Links T ι) (s : Finset T) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (f : ℝ → ℝ → ℝ) :=
  (-β) • ((∑ a ∈ univ \ s, D.A a) + t • ∑ i ∈ univ \ incident G s, V i) + D.fieldOut s f

theorem exterior_self (G : Links T ι) (s : Finset T) (hv : ∀ i, (V i).IsHermitian)
    (β t : ℝ) (f : ℝ → ℝ → ℝ) : (D.exterior G s V β t f).IsHermitian := by
  have hm : (∑ c ∈ univ \ s, D.A c).IsHermitian := by
    rw [IsHermitian,conjTranspose_sum]
    exact sum_congr rfl fun c _ => (D.base c).well.adj.eq
  have hn : (∑ i ∈ univ \ incident G s, V i).IsHermitian := by
    rw [IsHermitian,conjTranspose_sum]
    exact sum_congr rfl fun i _ => (hv i).eq
  exact ((hm.add (hn.smul (by simp [IsSelfAdjoint]))).smul
    (by simp [IsSelfAdjoint])).add (levels_adj _)

theorem exterior_split (G : Links T ι) (s : Finset T) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (f : ℝ → ℝ → ℝ) :
    D.thermal V β t + D.fieldOut s f =
      D.exterior G s V β t f + (-β) • D.patch G s V t := by
  rw [thermal,bare,total,← sum_sdiff (f:=D.A) (subset_univ s),
    ← sum_sdiff (f:=V) (subset_univ (incident G s)),exterior,patch,smul_add t,
    add_add_add_comm _ (∑ a ∈ s, _),smul_add (-β),add_right_comm]

theorem exterior_idle (h : Routed D.label G g α) (ha : a ∈ s) (J : Mat (Fock (D.piece a).X))
    (θ : R → ℝ) (β t : ℝ) (f : ℝ → ℝ → ℝ) :
    Commute (ship (D.piece a).injective J) (D.exterior G s (bundle α g θ) β t f) := by
  unfold exterior
  refine Commute.add_right (Commute.smul_right (Commute.add_right ?_ ?_) _)
    (D.remote_field ha J f)
  · exact Commute.sum_right _ _ _ fun c hc => D.remote_energy (a:=a) (c:=c)
      (fun he => (mem_sdiff.mp hc).2 (he ▸ ha)) J
  exact (Commute.sum_right _ _ _ fun i hi =>
    D.remote_bundle h (a:=a) (i:=i)
      (fun he => (mem_sdiff.mp hi).2 (in_incident.mpr ⟨a,ha,he⟩)) J θ).smul_right _

end Layout

end Embed

end Exciton
