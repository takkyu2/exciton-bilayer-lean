module

public import Exciton.LustreWeight

/-! Recover the physical angular density from the positive arc weights without a remainder. -/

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


variable {tol : ℝ}

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem intensity_sum (hn : Fintype.card (Sites s r N) < n₀) (t : Point N → ℝ) :
    ∑ j : Fin n₀, P.intensity hN (mesh n₀ j) t =
      (n₀:ℝ)*breadth P.W*(P.sample (realLift t) (noneAt N)).re /
      ‖P.basisValue hN (realLift t)‖ := by
  have he := congrArg Complex.re (q.extract_arcs hN hn t (noneAt N))
  simpa only [intensity,symbol,none_label,one_mul,radius,Complex.re_sum,Complex.div_ofReal_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
    Complex.natCast_im,Complex.mul_im,mul_zero,zero_mul,sub_zero,add_zero] using he

theorem density_branches (hn : Fintype.card (Sites s r N) < n₀) (t : Point N → ℝ) :
    let d₀ := Real.exp (P.β*(building h hu hw N).offset)
    density h hu hw P.ρ P.m P.β P.v P.κ₀ t =
      P.constantMass hN / ((n₀:ℝ)*breadth P.W*d₀) * Real.exp (-P.energy t) *
        ∑ j : Fin n₀, P.intensity hN (mesh n₀ j) t := by
  intro d₀
  have hn' : (n₀:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)).ne'
  have hb := (breadth_positive q.span).ne'
  have hc := (q.mass_pos hN).ne'
  have hd : d₀ ≠ 0 := (Real.exp_pos _).ne'
  rw [q.intensity_sum hN hn,P.scale_mass hN]
  change (P.sample (realLift t) (noneAt N)).re / d₀ = _
  field_simp

theorem pair_branches (hn : Fintype.card (Sites s r N) < n₀)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))
    (hi : i ≠ j) (b₁ b₂ : Bool) (t : Point N → ℝ) :
    let B := fun l : Fin n₀ => (P.intensity hN (mesh n₀ l) t : ℂ)
    let T := fun l : Fin n₀ => P.indicated hN t (mesh n₀ l) (twinLetter i j b₁ b₂)
    detected h hu hw P.ρ P.m P.β P.v P.κ₀ i j b₁ b₂ (realLift t) =
      harmonic i j (realLift t) * ((∑ l, B l * T l) / ∑ l, B l) := by
  have he := q.exact_mix hN hn hs t (twinLetter i j b₁ b₂)
  rw [show P.symbol (realLift t) (twinLetter i j b₁ b₂) = harmonic i j (realLift t)
    from twin_symbol hu hw s r hi b₁ b₂ _ _ _] at he
  dsimp only
  simp_rw [q.intensity_eq hN (room_mesh _) hs]
  change P.sample _ _ / P.sample _ _ = _ * P.arcMix hN t n₀
    (fun ψ => P.indicated hN t ψ (twinLetter i j b₁ b₂))
  rw [he,harmonic,mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

end Settings
end Tide

end Atlas

end Exciton
