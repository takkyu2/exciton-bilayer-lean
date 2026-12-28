module

public import Exciton.ReefRatio
public import Exciton.ArcContinuity
public import Exciton.SheenAnalytic

/-! Continuity in all site angles of the finitely many terms in the number projection. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan Torus Magnet Cold Embed Spread Fermi Virtual Coupled Desk
open Layout Thermal Ribbon Expansion Partitioned Clockwork Filter Topology
open scoped Kronecker ComplexConjugate ComplexOrder
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {N : Axis d → ℕ} [∀ i, NeZero (N i)]
    {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}

namespace Tide
open Glide Reservoir Knots Boreas.Vortex Torus.Trails
variable (hN : ∀ i, 3 ≤ N i) {P : Tide h hu hw N} {K ε η γ : ℝ} {ψ z : ℂ}

theorem continuous_tag_arc {Z X : Type} [TopologicalSpace X] [Fintype Z] [DecidableEq Z]
    {A : X → Mat (Fock Z)} (hA : Continuous A) (m : ℕ) (c ψ : ℂ) (W : ℝ) :
    Continuous fun y =>
      Glide.arc (fun z => taggedTrace m (A y) (c+z/W) ψ) (Real.pi*W) 0 := by
  have he (y : X) :
      Glide.arc (fun z => taggedTrace m (A y) (c+z/W) ψ) (Real.pi*W) 0 =
        ∑ i : Fock Z, A y i i *
          Glide.arc (fun z => monomial m (c+z/W) ψ i.1.card i.2.card) (Real.pi*W) 0 := by
    simp_rw [taggedTrace,← arc_scale]
    exact arc_sum (fun (i : Fock Z) (z : ℂ) =>
      A y i i * monomial m (c+z/W) ψ i.1.card i.2.card) (fun i => by unfold monomial; fun_prop) _ _
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ =>
    ((Matrix.entryLinearMap ℂ ℂ i i).continuous_of_finiteDimensional.comp hA).mul_const _

variable (P : Tide h hu hw N)
theorem continuous_read_arc (C : Point N → Option Letter) (ψ : ℂ) :
    Continuous fun θ : Point N → ℂ => Glide.arc (fun z =>
      readSource h hu hw P.ρ P.β P.v P.κ₀ P.m θ C ((P.a*P.F:ℝ)+z/P.W) ψ) (Real.pi*P.W) 0 := by
  simp only [read_tag,tagged_eq,reading]
  apply continuous_tag_arc
  exact ((meter_cont h hu hw P.κ₀).mul_const _).const_mul _

theorem continuous_symbol (C : Point N → Option Letter) :
    Continuous fun θ => P.symbol θ C := by
  unfold symbol labelValue
  exact continuous_finsetProd _ fun i _ => (diff_name _ _ _).continuous.comp
    (continuous_apply (registerHome (spineId s r i)))

theorem continuous_basis : Continuous (P.basisValue hN) := by
  have he : Continuous P.cosineField := by
    unfold cosineField landscape cosineTerm copyAngle
    fun_prop
  have hf (θ : Point N → ℂ) : P.basisValue hN θ =
      P.adjustment 0 θ (noneAt N) * P.basisValue hN 0 :=
    P.ref_turn hN 0 θ (noneAt N) 0 0
  refine Continuous.congr ?_ (fun θ => (hf θ).symm)
  exact ((P.continuous_symbol _).mul ((he.sub continuous_const).cexp)).mul_const _

omit [∀ i, NeZero (N i)] in
theorem continuous_realLift : Continuous (realLift (N:=N)) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
end Tide
end Atlas
end Exciton
