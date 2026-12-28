module

public import Exciton.SeaLeak

/-! The local polarization operator is scalar on the saturated kinetic subspace. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


open Embed
variable {c ε : ℝ} {u : Magnet.Band L}

def longitudinal (x : X) := liftField (singleHop x x) - 1

theorem longitudinal_full (hs : Alternating g L) (hr : Minimal g L) (x : X) :
    both g * longitudinal x * both g * twice (line X L.card) =
      weightAt g x • (both g * twice (line X L.card)) := by
  have he : both g * twice (line X L.card) = twice (packed g L.card) :=
    twice_mul ..
  have ht : profile g x * packed g L.card = (pedestal g x + weightAt g x) • packed g L.card := by
    rw [profile,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,full_local hs hr,add_smul]
  have hh : both g * liftField (singleHop x x) * both g = liftField (profile g x) * both g :=
    twice_projection (occupied_cut _) (compressed_site hs x)
  rw [longitudinal,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hh,(both_cut _).square,
    Matrix.sub_mul,Matrix.mul_assoc,he]
  simp only [twice,liftField,Matrix.add_mul,channel_mul,Matrix.one_mul,ht,
    channel_real_l,channel_real_r,← add_smul]
  unfold pedestal
  module

theorem col_line (h : Connected g U) (u : Magnet.Band L) :
    twice (line X u.val) * unitAt (frame h L) u u = unitAt (frame h L) u u := by
  apply rank_fix
  change twice (line X u.val) *ᵥ (slot u.val *ᵥ flat (h.vec (band_size u))) = _
  rw [mulVec_mulVec,← dock_slot,twice,channel_mul,line_dock,dock_slot]
  rfl

theorem col_kill (h : Connected g U) (hs : Alternating g L) (u : Magnet.Band L) :
    centered g U * unitAt (frame h L) u u = 0 := by
  have ht := single_gap (frame_floor h hs ((band_lo u).trans (band_hi u)))
  rw [unitAt,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact (show centered g U * frame h L = 0 from ht.low) ▸
    (by simp)

theorem col_squeeze (h : Connected g U) (hs : Alternating g L) (hr : Minimal g L)
    (hx : Lᶜ.card ≤ L.card) (x : X) :
    let W := unitAt (frame h L) (north hx) (north hx)
    W * both g * longitudinal x * both g * W = weightAt g x • (W * both g * W) := by
  let W := unitAt (frame h L) (north hx) (north hx)
  have hu := congrArg (fun H => H * W) (longitudinal_full hs hr x)
  have he : twice (line X L.card) * W = W := col_line h (north hx)
  simp only [Matrix.smul_mul,Matrix.mul_assoc,he] at hu
  have hh := congrArg (fun H => W * H) hu
  simpa only [W,Matrix.mul_assoc,Matrix.mul_smul] using hh

end Fermi

end Exciton
