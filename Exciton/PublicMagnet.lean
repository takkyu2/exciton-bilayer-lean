module

public import Exciton.ChargeFamily
public import Exciton.PortSize
public import Exciton.Samples
public import Exciton.Subspace
public import Exciton.PublicPlateau

/-! Interacting results independent of the dimer counterexample. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

open Filter Topology Torus Torus.Plateau Cold
open scoped ComplexOrder ComplexConjugate

open Magnet

theorem multiplet_proof : GroundMultiplet := by
  intro X E _ _ _ g U L hg hl hs
  refine ⟨fun n => H_hermitian g n U 0 0,?_⟩
  intro e m hm
  have hw := Magnet.window hg hl hs hm
  refine ⟨hw.1,hw.2,groundG g m U,G_limit g hm U,?_,fun _ => bulk hg hl⟩
  rintro k rfl hk hk'
  exact signed_sum hg hl hk hk'

theorem interior_proof : InteriorChargeGap := by
  intro κ Y _ U K p d
  obtain ⟨ν,ε,hn,he,h⟩ := Embed.uniform_gap K p d
  refine ⟨ν,ε,hn,he,?_⟩
  intro T X R _ _ _ _ _ _ τ e g t m hc hd hw ht hm B
  exact ⟨fun n k => joint_hermitian B n k U, h τ e g t m hc hd hw ht hm⟩

end Exciton
