module

public import Exciton.FieldTangent
public import Exciton.PatchCanonical

/-! A bound for the excitation density at every individual island in a possibly non-periodic sample. -/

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

def spotCost (p K d : ℕ) (β γ b t : ℝ) :=
  Real.log (9 * factor K (fare p K d β γ b t + 1) β γ (strength γ b d) t)

theorem local_density [Nonempty T] (hr : Routed D.label G g α)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hβ : 0 < β) (ht : |t| ≤ weakRadius p K γ b d) (hc : winter p K γ ≤ β)
    (hm : D.margin m p) (a : T) :
    (β*(γ/2)) * Thermal.mean (D.thermal (bundle α g 0) β t) (sectionAt Z m m) (1-D.P a) ≤
      spotCost p K d β γ b t * D.packet α g 0 m β t := by
  let ν := fare p K d β γ b t + 1
  let C := strength γ b d
  let f := taxBoth m ν 0
  let M := D.thermal (bundle α g 0) β t
  let Y := (β*(γ/2)) • (1-D.P a)
  have hn : 0 ≤ ν := add_nonneg (fare_ge _ _ _ hβ.le hg.1 _ _) zero_le_one
  have hf : BoundedShift f ν := by simpa [f] using taxBoth_shift m hn 0
  have hx : M.IsHermitian := D.thermal_adj (bundle_adj α g 0) β t
  have hy : Y.IsHermitian := (D.base a).well.cut.flip.adj.smul (by simp [IsSelfAdjoint])
  have hs := (count_window hg.1 hb ht hc).1
  have hh := D.patch_thermal hr 0 hd hb (bundle_norm hw 0) (fun _ _ hi => D.hop_free hr hi 0)
    hg hs hβ.le hK hn hf (s:={a}) (fun _ _ => rfl) ((hx.add (source_adj Z f)).add hy)
    (by rw [symm_self hx]; simp [faultsAt,Y])
  rw [card_singleton,pow_one] at hh
  have hp : 0 < factor K ν β γ C t := by unfold factor; positivity
  have he : (exp (M + Thermal.source Z f + Y)).trace.re ≤
      Real.exp (spotCost p K d β γ b t) * massOf (sectionAt Z m m) M := by
    rw [spotCost,Real.exp_log (mul_pos (by norm_num : (0:ℝ)<9) hp)]
    rw [mul_comm (9:ℝ),mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left (D.soft_cap hr hd hb hw hg hK hβ ht hc hm) hp.le)
  have ht' := field_tangent hx (D.thermal_keep α g 0 β t m) hy
    (show f m m = 0 by simp [f,taxBoth]) he
  unfold Y at ht'
  rw [map_smul,smul_eq_mul] at ht'
  exact ht'

end Layout

end Embed

end Exciton
