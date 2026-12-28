module

public import Exciton.CalmPlan

/-! Uniform positive alignment on every prescribed finite neighborhood on both sides of half filling. -/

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
  {S R' : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}

open Defect
variable {L m₀ : ℕ} {θ₀ : Point N → ℂ}

variable {m : ℕ} {ξ χ : Point N → ℝ}

variable {R : ℕ} {tol : ℝ} {n : ℕ}

include hN in
theorem sturdy (D : SettingsFor s R tol) (ha : D.b ≤ a)
    (hf : (motif d).Coefficients s r hw hu a F)
    (ht : tested h hu hw 0 (N:=N) m β v ((motif d).transverse s r hw hu a F) a F D.γ)
    (hm : m ≤ Fintype.card (Sites s r N))
    {o u : Point N} (ho : o ≠ u) (hd : distance o u ≤ R) (b c : Bool) :
    1/2 ≤ contrast h w U β v ((motif d).transverse s r hw hu a F) m o u b c := by
  let : NeZero D.T := ⟨D.res.ne'⟩
  have hp : 0 < a := zero_lt_one.trans_le (D.start.trans ha)
  have hx := align_microscopic h hu hw hN hf hp ht hm D.small D.eps D.shift D.T
    D.cost (D.temps a ha) ho b c
  have hy : (distance o u:ℝ)^2 * (3*D.ε) ≤ (R:ℝ)^2 * (3*D.ε) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _)
      (mul_nonneg (by norm_num) D.eps.le)
  linarith [D.radius,(abs_le.mp hx).2]

def related (V m n : ℕ) := m = n ∨ m+n = V

include hN in
theorem pair_coverage (D : SettingsFor s R tol) (ha : D.b ≤ a)
    (he : ∀ i, Even (side s r i * N i))
    (hf : (motif d).Coefficients s r hw hu a F)
    (hk : 0 < (motif d).transverse s r hw hu a F)
    (hk' : (motif d).transverse s r hw hu a F * Fan.count (Arm d) r ≤ 4)
    (ht : tested h hu hw 0 (N:=N) n β v ((motif d).transverse s r hw hu a F) a F D.γ)
    (hm : m ≤ Fintype.card (Sites s r N)) (hb : 0 ≤ β)
    (hn : related (Fintype.card (Sites s r N)) m n)
    {o u : Point N} (ho : o ≠ u) (hd : distance o u ≤ R) (b c : Bool) :
    (1 / (2*amplitudeBound s)) * (Fintype.card (Wood d s r):ℝ)^2 ≤
      observedSum h w U β v m o u b c := by
  apply unsigned_density h hN (hu:=hu) hm hb hk hk'
  have hh : n ≤ Fintype.card (Sites s r N) := by unfold related at hn; omega
  have ht' := sturdy h hu hw hN D ha hf ht hh ho hd b c
  rcases hn with rfl|hn
  · exact ht'
  rw [contrast_complement h hN he hn _ _ _ ho]
  exact ht'

end Atlas

end Exciton
