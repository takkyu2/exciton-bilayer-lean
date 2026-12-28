module

public import Exciton.PublicBounds
public import Exciton.GroundResponse
public import Exciton.Padlock
public import Exciton.TwoSlopes

/-! A single explicit periodic counterexample for each prescribed rational imbalance. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

open Filter Topology Torus Torus.Plateau Cold
open scoped ComplexOrder ComplexConjugate

theorem insulation_proof : AllTemperatures := by
  refine ⟨⟨scale_pos,fun q _ => cutoff_pos q⟩,?_⟩
  intro p q _ hp hpq ha ι _ _ hd hi a h U hh hc hu hs P w
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hd
  have ht : h < 2 := (hc.trans (cutoff_le q)).trans_lt (by norm_num [scale])
  have hw := Plateau.both a hp hpq hh ht
  have hab : |U| ≤ scale := (abs_of_pos hu).trans_le hs
  refine ⟨hw, two_layers hw,?_,?_⟩
  · intro N _ hN W m V
    have hm : 0 < m := by
      dsimp [m,filling]
      exact Nat.mul_pos (by omega) (prod_pos fun i _ => NeZero.pos _)
    exact ⟨filling_eq a p q N,hm,filling_lt a hpq N,hw.periodic N,fun _ hb =>
      ⟨cluster_all a hp hpq ha hN hi hh.le hc hab hb,
       (insulator_modes a hp hpq ha hN hi hh.le hc hab hb).2⟩⟩
  · intro K
    obtain ⟨n,hn⟩ := stiffness_all a hp hpq ha hi K hh.le hc
    exact ⟨n,fun j hj N _ hn' hk β => hn j hj N hn' hk U β hab⟩

theorem insulating_ground_proof : InsulatingGround := by
  intro p q _ hp hpq ha ι _ _ _ hi a h U hh hc hu hs N _ hn P S w m V
  have ht : |h| ≤ scale := (abs_of_pos hh).trans_le (hc.trans (cutoff_le q))
  have hv : |U| ≤ scale := (abs_of_pos hu).trans_le hs
  refine ⟨H_hermitian (grid w) m U, array_excitation a hpq ha hn hi ht hv,?_,?_⟩
  · intro x y
    exact ⟨_,G_limit (grid w) (filling_lt a hpq N).le U x y,
      ground_cluster a hp hpq ha hn hi ht hv x y⟩
  · intro n hn' r s hr hs
    have ht' := stiffness_limit a hpq ha hn hi ht hv hr hs
    exact ⟨ht'.1.1,ht'.1.2,ht'.2,ground_stiffness a hp hpq ha hn hi ht hv hn' hr hs⟩

theorem plateau_proof : PlateauEnergies := by
  intro p q _ _ hpq ha ι _ _ _ hi a h U hh hc hu hs N _ hn P g m V
  refine ⟨fun n r => joint_hermitian g n r U,?_⟩
  intro E n r hn' hr'
  have ht : |h| ≤ scale := (abs_of_pos hh).trans_le (hc.trans (cutoff_le q))
  have hv : |U| ≤ scale := (abs_of_pos hu).trans_le hs
  refine ⟨array_penalty a hpq ha hn hi ht hv hn' hr',?_⟩
  intro h' D
  rw [← abs_of_pos hh] at h'
  exact ⟨two_slopes a hpq ha hn hi h' hu hs hn' hr',
    one_particle a hpq ha hn hi h' hu hs hn' hr',
    fun _ _ => charge_gap a hpq ha hn hi h' hu hs hn' hr'⟩

end Exciton
