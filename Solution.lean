module

public import Exciton.BeaconModel
public import Exciton.PublicMagnet

-- Additional checked estimates for alternative cells and intermediate representations.
public import Exciton.AllSparse
public import Exciton.AvensDensity
public import Exciton.ExchangeContrast
public import Exciton.MedialOrder
public import Exciton.ReserveReach

/-! Public theorems. Challenge is checked independently of this import closure. -/

@[expose] public section
namespace Exciton

theorem bilayer_phases : BilayerPhases := bilayer_proof

theorem canonical_response : CanonicalResponse := response_proof

theorem plane_bounds : PlaneBounds := plane_proof

theorem fixed_distance : LocalFloor := local_proof

theorem no_flat_bands : TwoBandSigns := dispersion_proof

theorem all_temperatures : AllTemperatures := insulation_proof

theorem insulating_ground : InsulatingGround := insulating_ground_proof

theorem plateau_energies : PlateauEnergies := plateau_proof

theorem ground_multiplet : GroundMultiplet := multiplet_proof

theorem interior_charge : InteriorChargeGap := interior_proof

end Exciton
