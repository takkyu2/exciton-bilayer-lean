module

public import Exciton.ReefTrial

/-! A local change of the insertion between two arbitrary clear backgrounds. -/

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

variable {ξ : ℝ} {i j : Point N} {b₁ b₂ : Bool} {t u : Point N → ℝ}
  {A B : Edge N → ℝ} {C : Point N → Option Letter}

variable {D : Point N → Option Letter} {θ φ : Point N → ℂ} {k : ℕ}

structure Edit (i : Point N) (C D : Point N → Option Letter) : Prop where
  before : clear C
  after : clear D
  off : ∀ o, o ≠ i → C o = D o

omit [∀ i, NeZero (N i)] in
theorem Edit.editing (hc : Edit i C D) (ht : coverBand θ) :
    Data.localAt ⟨θ,C,ht,hc.before⟩ ⟨θ,D,ht,hc.after⟩ i :=
  fun o ho => ⟨rfl,hc.off o ho⟩

omit [∀ i, NeZero (N i)] in
theorem edit_first (i j : Point N) (b₁ b₂ : Bool) :
    Edit i (solo j b₂ false) (twinLetter i j b₁ b₂) :=
  ⟨solo_clear j b₂ false,twin_clear i j b₁ b₂,fun o ho => by simp [solo,twinLetter,ho]⟩

omit [∀ (i : Axis d), NeZero (N i)] in
theorem edit_second (j : Point N) (b₂ : Bool) :
    Edit j (noneAt N) (solo j b₂ false) :=
  ⟨none_clear,solo_clear j b₂ false,fun o ho => (solo_off j b₂ false o ho ho).symm⟩

def quotient (P : Tide h hu hw N) (C D : Point N → Option Letter) (ψ z : ℂ) (θ : Point N → ℂ) :=
  P.curve hN θ D ψ z / P.curve hN θ C ψ z

namespace Settings
variable (q : P.Settings K ε η γ)
include q hN

variable (hc : Edit i C D) (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2)
include hc hp hz

theorem quotient_live : LiveField (P.quotient hN C D ψ z) :=
  (q.living hN hc.after hp hz).div (q.living hN hc.before hp hz)

theorem quotient_close (ht : coverBand θ) :
    ‖P.quotient hN C D ψ z θ - 1‖ ≤ 4*γ := by
  have hh := q.at_one hN (hc.editing ht) hp hz
  simp only [Data.traceRatio] at hh
  exact hh

theorem quotient_norm (ht : coverBand θ) :
    ‖P.quotient hN C D ψ z θ‖ ≤ 2 := by
  have he := norm_le_norm_sub_add (P.quotient hN C D ψ z θ) 1
  rw [norm_one] at he
  linarith only [he,q.quotient_close hN hc hp hz ht,q.upper]

theorem quotient_local (ht : coverBand θ) (hv : coverBand φ)
    (ha : ∀ o, Torus.distance i o ≤ k+1 → θ o = φ o) :
    ‖P.quotient hN C D ψ z θ - P.quotient hN C D ψ z φ‖ ≤ 40*γ*fade k := by
  have hh := q.buffered hN (hc.editing ht) (hc.editing hv) (k₀:=k)
      (fun o ho => ⟨ha o ho,rfl⟩) (fun o ho => ⟨ha o ho,rfl⟩) hp hz
  simp only [Data.traceRatio] at hh
  have hh' : ‖P.quotient hN C D ψ z θ / P.quotient hN C D ψ z φ - 1‖ ≤ 20*γ*fade k := hh
  have hn := (q.quotient_live hN hc hp hz).active _ hv
  rw [div_sub_one hn,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)] at hh'
  exact hh'.trans ((mul_le_mul_of_nonneg_left (q.quotient_norm hN hc hp hz hv)
    (mul_nonneg (by linarith only [q.pos] : 0 ≤ 20*γ) (fade_nonneg k))).trans_eq (by ring))

end Settings
end Tide
end Atlas
end Exciton
