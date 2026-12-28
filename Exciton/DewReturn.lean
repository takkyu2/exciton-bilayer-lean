module

public import Exciton.DewCore
public import Exciton.OffNetwork

/-! Decompose a microscopic trace exactly into marked local heat traces and untouched exchange terms. -/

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

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

open Expansion
variable {ρ : ℝ} {Y : Finset ι}


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
variable {z : ι → ℂ} {R₀ : ℝ}

theorem outside_core (hr : Routed D.label G g α) (θ : R → ℝ) (hi : I ⊆ F)
    (ha : a ∉ footprint G F) (β t : ℝ) :
    Commute (D.A a)
      (D.contactCore G (bundle α g θ) F I β t + D.gain G (bundle α g θ) (β*t^2) Fᶜ) := by
  have he (s : Finset ι) : Commute (D.A a) (D.gain G (bundle α g θ) (β*t^2) s) :=
    (Commute.sum_right _ _ _ fun i _ => D.energy_second hr a i θ).smul_right _
  have hb (i) (hi' : i ∈ I) : Commute (D.A a) (bundle α g θ i) := by
    have ht : Based D.label (footprint G F) (bundle α g θ i) :=
      D.bundle_based (e:=id) hr (fun _ hl => mem_biUnion.mpr ⟨i,hi hi',hl⟩) θ
    exact (D.A_based (e:=id) (a:=a) (mem_singleton_self a)).commute ht (by simpa)
  exact ((((Commute.sum_right _ _ _ fun c _ => D.commuting a c).add_right
    ((Commute.sum_right _ _ _ hb).smul_right t)).smul_right (-β)).add_right (he _)).add_right (he _)

theorem blend_series (hr : Routed D.label G g α) (θ : R → ℝ) (hi : I ⊆ F) (β t : ℝ) :
    exp (D.blend G (bundle α g θ) Iᶜ β t) =
      ∑ r₀ ∈ ((footprint G F)ᶜ).powerset,
        D.residueAt β (footprint G F)ᶜ r₀ *
          exp (D.contactCore G (bundle α g θ) F I β t + D.gain G (bundle α g θ) (β*t^2) Fᶜ) := by
  rw [D.blend_decompose G _ hi,thaw,← neg_smul,Matrix.exp_add_of_commute _ _
    ((Commute.sum_left _ _ _ fun a ha => D.outside_core hr θ hi (mem_compl.mp ha) β t).smul_left _),
    ← D.split_exp,Matrix.sum_mul]

def markedSample (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (F : Finset ι) (r₀ : Finset T) (M N : Mat (Fock Z)) :=
  mixed (fun I => meanTrace (N * D.residueAt β (footprint G F)ᶜ r₀ *
    exp (D.contactCore G V F I β t + M))) F

theorem all_marks (hr : Routed D.label G g α) (θ : R → ℝ)
    (β t : ℝ) (N : Mat (Fock Z)) :
    meanTrace (N * exp (D.thermal (bundle α g θ) β t)) =
      ∑ F : Finset ι, ∑ r₀ ∈ ((footprint G F)ᶜ).powerset,
        D.markedSample G (bundle α g θ) β t F r₀ (D.gain G (bundle α g θ) (β*t^2) Fᶜ) N := by
  let f (I : Finset ι) := meanTrace (N * exp (D.blend G (bundle α g θ) Iᶜ β t))
  have hh : f univ = meanTrace (N * exp (D.thermal (bundle α g θ) β t)) := by
    have ht : mute ∅ (bundle α g θ) = bundle α g θ := by funext; simp [mute]
    simp [f,blend,gain,ht]
  rw [← hh,← recover f univ,subtotal,powerset_univ]
  refine sum_congr rfl ?_
  intro F _
  rw [empty_union]
  unfold markedSample
  rw [mixed_sum]
  apply mixed_congr
  intro I hi
  simp only [f,D.blend_series hr θ hi,meanTrace,Matrix.mul_sum,trace_sum,sum_div,
    Matrix.mul_assoc]

end Layout

end Embed

end Exciton
