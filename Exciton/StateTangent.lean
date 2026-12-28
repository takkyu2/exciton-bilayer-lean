module

public import Exciton.GroundTrack

/-! An eigenmatrix tangent for the canonical response in both experiments. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Magnet Filter Topology Winding
open scoped ComplexOrder ComplexConjugate ContDiff
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U : ℝ} {A B : E → ℝ} {M : Mat (Fixed X m)}

theorem state_tangent (h : Connected g U) (hm : m ≤ Fintype.card X)
    (hs : UnitState g U M) (A B : E → ℝ)
    (hj : deriv (deriv (track g m U B)) 0 = deriv (deriv (track g m U A)) 0) :
    ∃ W, Tangent (observations X m) U (groundEnergy g m U 0 0) (-drift g m U 0)
      M (deriv (track g m U A) 0) (deriv (track g m U B) 0)
        (deriv (deriv (track g m U A)) 0) (groundCurvature g m U A B) W := by
  let _ := fixed_nonempty hm
  let L (t : ℝ) := H g m U (t • A) (t • B)
  let e := lowestAt g m U A B
  obtain ⟨de,d₂,_⟩ := near_limit h hm A B
  have hi : L 0 *ᵥ flat M = e 0 • flat M := by
    simp only [L,e,lowestAt,zero_smul]
    exact hs.first
  have hj' : ∀ w, L 0 *ᵥ w = e 0 • w → (star (flat M) ⬝ᵥ w) • flat M = w := by
    simp only [L,e,lowestAt,zero_smul]
    exact fun _ => hs.component h hm
  obtain ⟨R,hr,he⟩ := eigen_curve (H:=L) (e:=e) (fun _ => H_hermitian ..) (fun _ => rfl)
    de ((H_smooth g m U A B).differentiable (by norm_num)) hi hs.unit hj'
  have hv : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ R t ∧
      applyH (observations X m) U (track g m U A t) (track g m U B t) (R t) = e t • R t := by
    filter_upwards [he] with t ht
    refine ⟨ht.1,flat_inj ?_⟩
    rw [← physical h.proper,flat_smul]
    exact ht.2
  have hn := hs.unit
  rw [flat_product,hs.positive.isHermitian.eq] at hn
  have ht := tangent_of_eigen (fun x => (show (observations X m x).IsHermitian from
    O_adj ..)) (track_self g m U A) (track_self g m U B) (track_smooth ..) (track_smooth ..)
    de d₂ (stationary h.proper hm U A B) hv hr hs.positive.isHermitian hn
    (by simp [track,Winding.path]) hj
  refine ⟨deriv R 0,?_⟩
  rw [zero_smul,zero_smul,
    show track g m U A 0 = -drift g m U 0 by simp [track,Winding.path]] at ht
  exact ht


end EdgeLimit

end Exciton
