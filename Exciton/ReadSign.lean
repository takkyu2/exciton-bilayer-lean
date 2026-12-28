module

public import Exciton.ReadAssign

/-! Cancellation of normalization constants after exact charge selection. -/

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
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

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


open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}
open Census
open Filter Topology
variable {a : ℝ}
open Knots
variable {A L : Finset (Point N)} {η : ℝ}
open Reservoir
variable {t₁ C₁ : ℝ}
variable {ω b₀ b₁ δ y : ℝ}
variable {z : ℂ} {K : ℝ}

theorem sign_bare {u v : ℂ} {m : ℕ} (hu : u.im = 0) (hv : 0 < v)
    (he : 0 < ((m:ℂ)*u/v).re) : 0 < u := by
  refine Complex.pos_iff.mpr ⟨?_,hu.symm⟩
  obtain ⟨hp,hq⟩ := Complex.pos_iff.mp hv
  rw [Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    hu,← hq] at he
  by_contra! hn
  apply he.not_ge
  simpa [mul_assoc] using div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
      (mul_nonpos_of_nonpos_of_nonneg hn hp.le)) (Complex.normSq_nonneg v)

open Glide
variable {p : ℕ}

theorem sector_ratio (ha : 0 < a) (hc : 1 ≤ spanR d s r a F)
    (hy : centeredFor hu hw d s r a F y)
    (hm : (p:ℝ) = (1+y)*Fintype.card (Sites s r N)/2)
    (hp : p ≤ Fintype.card (Sites s r N))
    (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (_hb : clear B) (x : ℝ) :
    atoms (packetValue h hu hw ρ B θ a F) (Fintype.card (Sites s r N)) (spanR d s r a F) x /
      atoms (packetValue h hu hw ρ (noneAt N) θ a F) (Fintype.card (Sites s r N)) (spanR d s r a F) x =
    sector h hu hw ρ B θ a F p / sector h hu hw ρ (noneAt N) θ a F p / labelValue hu hw B θ a F := by
  have ht : normalizer h hu hw ρ B θ a F =
      labelValue hu hw B θ a F * normalizer h hu hw ρ (noneAt N) θ a F := by
    rw [normalizer,normalizer,none_label,one_mul,mul_left_comm]
  have hn := packet_normal h hu hw ρ (noneAt N) θ ha F hθ none_clear
  rw [assigned h hu hw ρ B θ hc hy hm hp,assigned h hu hw ρ (noneAt N) θ hc hy hm hp,ht,
    ← div_div,ratio_plain hn,div_right_comm,mul_div_mul_left _ _ (by
      exact_mod_cast (show 2*Fintype.card (Sites s r N)+1 ≠ 0 by omega))]

end Atlas

end Exciton
