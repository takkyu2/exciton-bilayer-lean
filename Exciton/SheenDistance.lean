module

public import Exciton.SheenBand

/-! Spatial response of the one-letter ratio to a distant complex angle on the same arc. -/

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


omit hg in
theorem imprint_disk (ht : coverBand θ) (hv : coverBand φ) (hz : ‖z₀‖ ≤ 2)
    (ha : ∀ o, o ≠ j → θ o = φ o) (hd : k₀+1 < Torus.distance i j) (b₁ b₂ : Bool) :
    let f := P.line hN θ (noneAt N) ψ
    let g := P.rotated hN θ φ (noneAt N) ψ
    let h' := P.line hN θ (solo i b₁ b₂) ψ
    let j' := P.rotated hN θ φ (solo i b₁ b₂) ψ
    ‖j' z₀/f z₀ - (g z₀/f z₀) * (h' z₀/f z₀)‖ ≤ 80*γ*fade k₀ := by
  intro f g h' j'
  have hh := q.in_ball hN hv ht hp hz (i:=i) (k₀:=k₀)
    (fun o ho => (ha o (by rintro rfl; omega)).symm) b₁ b₂
  have hn := q.single_ne hN ht hp hz i b₁ b₂
  rw [div_sub_one hn,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (q.single_norm hN ht hp hz i b₁ b₂)
    (mul_nonneg (by linarith [q.pos]) (fade_nonneg k₀)))
  have he : ‖g z₀ / f z₀‖ ≤ 2 := by
    have hm := norm_le_norm_sub_add (g z₀ / f z₀) 1
    have hc : Close f g (Fintype.card (Point N)) (4*γ) P.W :=
      q.turned_close hN ht hv none_clear hp j i i ha (fun _ _ _ => rfl)
    rw [norm_one] at hm
    linarith [hc.center z₀ hz,q.upper]
  have hu := norm_ne_zero_iff.mp (ne_of_eq_of_ne (q.unit hN ht) one_ne_zero)
  have eq : j' z₀/f z₀ = (g z₀/f z₀)*P.message hN φ ψ z₀ (solo i b₁ b₂) := by
    unfold j' g f
    rw [q.rotated_eq hN ht,q.rotated_eq hN ht,q.line_eq hN ht,mul_div_mul_right _ _ hu,
      mul_div_mul_right _ _ hu,message,mul_comm,div_mul_div_cancel₀ (q.curve_ne hN hv none_clear hp hz)]
  unfold h'
  rw [eq,q.message_eq hN ht,← mul_sub,norm_mul]
  exact (mul_le_mul he hh' (norm_nonneg _) zero_le_two).trans_eq (by ring)

include hs

theorem far_change (hv : coverBand φ) (ha : ∀ o, o ≠ j → realLift t₀ o = φ o)
    (hd : k₀+1 < Torus.distance i j) (b₁ b₂ : Bool) :
    ‖P.imprint hN φ ψ (solo i b₁ b₂) - P.indicated hN t₀ ψ (solo i b₁ b₂)‖ ≤
      2560*γ*fade k₀ + 25608*γ/Fintype.card (Point N) := by
  have ht : coverBand (realLift t₀) := by simp [coverBand,realLift]
  have hb := q.turned_close hN ht hv none_clear hp j i i ha (fun _ _ _ => rfl)
  have hc := q.turned_close hN ht hv (solo_clear i b₁ b₂) hp j i i ha (solo_off i b₁ b₂)
  have ha' := q.line_close hN ht (solo_clear i b₁ b₂) hp i i (solo_off i b₁ b₂)
  have hd' : Close (P.line hN (realLift t₀) (noneAt N) ψ)
      (P.line hN (realLift t₀) (solo i b₁ b₂) ψ) (Fintype.card (Point N)) (4*γ) P.W :=
    ⟨fun z hz => (ha'.center z hz).trans (by linarith [q.pos]),ha'.far⟩
  have he := (q.wide_profile hN hp hg t₀).influence hb hd'
    (P.rotated_smooth hN _ _ _ _) (P.line_smooth hN _ _ _)
    (mul_nonneg (by linarith [q.pos] : 0 ≤ 80*γ) (fade_nonneg k₀))
    (fun z hz => q.imprint_disk hN hp ht hv hz ha hd b₁ b₂) hc
    (P.rotated_smooth hN _ _ _ _) (q.wide_size hs)
  have hu := norm_ne_zero_iff.mp (ne_of_eq_of_ne (q.unit hN ht) one_ne_zero)
  dsimp only at he
  rw [q.rotated_arc hN ht,q.rotated_arc hN ht,mul_div_mul_left _ _ hu] at he
  exact he.trans_eq (by ring)

end Settings
end Tide

end Atlas

end Exciton
