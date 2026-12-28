module

public import Exciton.PatchThermal

/-! Arbitrary additional Hermitian interactions on the exterior may be retained in the comparison. -/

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

variable {J F I B : Finset ι} {g' : Net Z R}

variable {f : ℝ → ℝ → ℝ}

def Idle (s : Finset T) (M : Mat (Fock Z)) :=
  ∀ a ∈ s, ∀ J, Commute (ship (D.piece a).injective J) M

theorem exterior_extra (hr : Routed D.label G g α) (θ : R → ℝ)
    (β t : ℝ) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hw : W.IsHermitian) (ho : D.Idle s W) (hn : W ≤ N) :
    (exp (D.exterior G s (bundle α g θ) β t f + W)).trace.re ≤
      ((4:ℝ)^K)^s.card * (Real.exp (fieldCost K ν s) *
        (exp (D.thermal (bundle α g θ) β t + Thermal.source Z f + N)).trace.re) := by
  have ha := (D.exterior_self G s (bundle_adj α g θ) β t f).add hw
  have hb := ((D.thermal_adj (bundle_adj α g θ) β t).add
    (show (D.fieldOut s f).IsHermitian from levels_adj _)).add hw
  have hp := D.force_cut s
  have hc : Commute W (D.force s) := by
    apply D.force_comm
    intro a ha'
    unfold P
    rw [← (D.piece a).ship_proj]
    exact (ho _ ha' _).symm
  refine (D.idle_bound ha hK s
    (fun a ha' J => (D.exterior_idle hr ha' J θ β t f).add_right (ho a ha' J))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hj := peierls ha hb hp ((D.exterior_force hr θ s β t f).add_left hc) 0
  rw [add_sub_add_right_eq_sub,D.exterior_split G s _ β t f,add_sub_cancel_left,
    ← D.exterior_split] at hj
  have hz : Thermal.mean (D.exterior G s (bundle α g θ) β t f + W) (D.force s)
      ((-β) • D.patch G s (bundle α g θ) t) = 0 := by
    rw [map_smul]
    simp [Thermal.mean,D.patch_forced hr,massOf]
  rw [hz,add_zero,add_zero,one_mul,Real.exp_zero,one_mul] at hj
  refine (hj.trans ((mass_mono hb hp.le).trans_eq (by simp [massOf]))).trans (trace_upper hb ?_)
  refine (add_le_add (add_le_add le_rfl (D.move_field hK hν hf s).2) hn).trans_eq ?_
  abel

set_option maxHeartbeats 400000 in
theorem patch_extra (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hv : ∀ i, ‖V i‖ ≤ b)
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (hg : D.uniform γ) (h : Small γ b C t d) (he : 0 ≤ β)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hx : ∀ i ∉ incident G s, V i = bundle α g θ i)
    (hw : W.IsHermitian) (ho : D.Idle s W) (hn : W ≤ N)
    (hm : M.IsHermitian)
    (hm' : M ≤ symmPart (D.thermal V β t) + Thermal.source Z f + (β*(γ/2)) • D.faultsAt s + W) :
    (exp M).trace.re ≤ (factor K ν β γ C t)^s.card *
      (exp (D.thermal (bundle α g θ) β t + Thermal.source Z f + N)).trace.re := by
  have h₁ := add_le_add (D.incident_order α g θ hd hb hv hz hg h he hK hν hf hx) (le_refl W)
  rw [add_right_comm (D.exterior G s (bundle α g θ) β t f) _ W] at h₁
  refine (trace_upper hm (hm'.trans h₁)).trans ((mul_le_mul_of_nonneg_left
    (D.exterior_extra hr θ β t hK hν hf hw ho hn) (Real.exp_pos _).le).trans_eq ?_)
  rw [factor,mul_pow,← Real.exp_nat_mul,← mul_assoc,← mul_assoc,mul_comm
    (Real.exp _),mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
  congr 3
  unfold fieldCost tollPer
  ring

end Layout

end Embed

end Exciton
