module

public import Exciton.Statements

/-! Canonical inequalities for the physical electrons. All bounds use the full occupation basis. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

open Filter Topology Torus Torus.Plateau Cold
open scoped ComplexOrder ComplexConjugate

theorem response_proof : CanonicalResponse := by
  intro X E _ _ _ g hg m hm U β hu hb A B
  exact ⟨Z_pos g hm U β A B, free_smooth g hm U β A B,
    G_nonneg hg hm hu hb.le A, free_dominance hg hm hu hb A, curvature_le hg hm hu hb A⟩

theorem plane_proof : PlaneBounds := by
  intro t β ht hb ε he
  obtain ⟨n,h⟩ := plane_occupation ht hb he
  refine ⟨n,?_⟩
  intro ι _ _ hi S _ hs w hw m hm U A
  exact ⟨algebraic hi hs w ht hw hm U hb A,fun hv => h hi S hs hv w hw m hm U A⟩

theorem local_proof : LocalFloor := by
  intro d a h U β p hh ha hu hb hp
  have hc := Spread.distanceFloor_pos hp hu hb (hh.trans ha).le h β (2*d) 0
  simp only [Spread.distanceFloor, pow_zero, pow_one] at hc
  refine ⟨_,hc,?_⟩
  intro ι _ _ hi S _ hs w hw m hm hf x y hn
  subst d
  exact Spread.finite_distance hs hm hw hu hb hp hf hn

theorem dispersion_proof : TwoBandSigns := by
  intro ι _ _ P _ w t h hw
  exact two_layers hw

end Exciton
