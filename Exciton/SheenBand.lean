module

public import Exciton.Sheen

/-! Blank profiles on a widened band, for local perturbations of one angle. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

variable {φ : Point N → ℂ}

open Knots
variable {i : Point N} {k₀ : ℕ}

variable {j : Point N} {x y x' y' : ℂ}

variable {b₁ b₂ b₃ : Bool}

variable {t₀ : Point N → ℝ}

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


variable (hp : phaseRoom ψ) (hg : 4*γ ≤ 1/1000000)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))

include hp hg

theorem wide_profile (t : Point N → ℝ) :
    Shape (P.line hN (realLift t) (noneAt N) ψ) (Fintype.card (Point N)) (4*γ) P.W := by
  have hf := q.profile_real hN t hp
  exact ⟨hf.positive,by linarith [q.pos],hg,hf.radius,hf.smooth,
    q.wide_band hN (by simp [realLift]) hp,hf.real,hf.tail⟩

omit hp hg hN in
theorem wide_size (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) :
    128*(1+Real.pi*P.W) ≤ 4*γ*Fintype.card (Point N) :=
  hs.trans (mul_le_mul_of_nonneg_right (by linarith [q.pos]) (by positivity))

include hs

theorem gauge_ne (hv : coverBand φ) (i : Point N)
    (ha : ∀ o, o ≠ i → realLift t₀ o = φ o) :
    P.gaugeArc hN φ ψ (noneAt N) ≠ 0 := by
  have ht : coverBand (realLift t₀) := by simp [coverBand,realLift]
  have hb := q.turned_close hN ht hv none_clear hp i i i ha (fun _ _ _ => rfl)
  have hz := (q.wide_profile hN hp hg t₀).half hb (P.rotated_smooth hN _ _ _ _) (q.wide_size hs)
  intro he
  rw [q.rotated_arc hN ht,he,mul_zero,zero_div,norm_zero] at hz
  norm_num at hz

theorem imprint_near (hv : coverBand φ) (i j : Point N) (b₁ b₂ : Bool)
    (ha : ∀ o, o ≠ j → realLift t₀ o = φ o) :
    ‖P.imprint hN φ ψ (solo i b₁ b₂)-1‖ ≤ 10256*γ := by
  have ht : coverBand (realLift t₀) := by simp [coverBand,realLift]
  have hb := q.turned_close hN ht hv none_clear hp j i i ha (fun _ _ _ => rfl)
  have hc := q.turned_close hN ht hv (solo_clear i b₁ b₂) hp j i i ha (solo_off i b₁ b₂)
  have hf := q.wide_profile hN hp hg t₀
  have hz := hf.near_one hb (P.rotated_smooth hN _ _ _ _) (q.wide_size hs)
  have he := hf.near_one hc (P.rotated_smooth hN _ _ _ _) (q.wide_size hs)
  have hm := compare_near he hz (by linarith)
  have hu := norm_ne_zero_iff.mp (ne_of_eq_of_ne (q.unit hN ht) one_ne_zero)
  rw [div_div_div_cancel_right₀ (hf.arc_ne (q.wide_size hs)),q.rotated_arc hN ht,
    q.rotated_arc hN ht,mul_div_mul_left _ _ hu] at hm
  exact hm.trans_eq (by ring)

end Settings
end Tide

end Atlas

end Exciton
