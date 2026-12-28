module

public import Exciton.ViewIndex
public import Exciton.LustreJoint

/-! Uniform calibrated readings and block averages for an exact pair of particle numbers. -/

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

def averageFloor (s : ℕ) := 1 / (2*amplitudeBound s)

theorem averageFloor_pos (s : ℕ) : 0 < averageFloor s :=
  div_pos one_pos (mul_pos (by norm_num) (positive_amplitude s))

theorem above_half {m V : ℕ} {y : ℝ} (hm : m ≤ V) (hy : |2*(m:ℝ)-V| = y*V) :
    ∃ n, related V m n ∧ (n:ℝ) = (1+y)*V/2 := by
  rcases le_total (V:ℝ) (2*m) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hy
    exact ⟨m, Or.inl rfl,by linarith⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hy
  refine ⟨V-m,Or.inr (by omega),?_⟩
  rw [Nat.cast_sub hm]
  linarith

theorem scaled_sites (d : Bool) (s r : ℕ) (hk : 0 < κ)
    (hk' : κ * Fan.count (Arm d) r ≤ 4) :
    κ*howMany d s r ≤ Real.sqrt (1/(2*averageFloor s)) := by
  have hl := price_upper d s r hk hk'
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow,averageFloor]
  have ha := positive_amplitude s
  rw [show (1:ℝ)/(2*(1/(2*amplitudeBound s))) = amplitudeBound s by field_simp]
  exact hl

include hN in
theorem make_visible (D : SettingsFor s R tol) (ha : D.b ≤ a)
    (he : ∀ i, Even (side s r i * N i))
    (hf : (motif d).Coefficients s r hw hu a F)
    (hk : 0 < (motif d).transverse s r hw hu a F)
    (hk' : (motif d).transverse s r hw hu a F * Fan.count (Arm d) r ≤ 4)
    (ht : ∀ ρ, tested h hu hw ρ (N:=N) n β v ((motif d).transverse s r hw hu a F) a F D.γ)
    (hs : ∀ ρ : Axis d → ℝ, Mixture (N:=N) (side s r)
      (faceTotal h hu hw a ((motif d).transverse s r hw hu a F)) ρ tol
      (density h hu hw ρ n β v ((motif d).transverse s r hw hu a F)))
    (hj : JointAngles (N:=N) (side s r) (faceTotal h hu hw a ((motif d).transverse s r hw hu a F))
      0 tol (density h hu hw 0 n β v ((motif d).transverse s r hw hu a F))
      (fun o u ξ =>
        (detected h hu hw 0 n β v ((motif d).transverse s r hw hu a F) o u true true (realLift ξ)).re))
    (hm : m ≤ Fintype.card (Sites s r N)) (hb : 0 ≤ β)
    (hn : related (Fintype.card (Sites s r N)) m n) :
    let k := (motif d).transverse s r hw hu a F
    Visible (specimen h w v N) m U β k (averageFloor s) tol R (angleMesh d r)
      (faceTotal h hu hw a k) (listSite h) (listColor d s r) := by
  let k := (motif d).transverse s r hw hu a F
  refine ⟨?_,fun ρ => density h hu hw ρ n β v k,?_,?_⟩
  · intro o u ho hd
    rw [list_sum]
    exact pair_coverage h hu hw hN D ha he hf hk hk' (ht 0) hm hb hn ho hd true true
  · intro ρ
    exact ⟨((ht ρ).mass hN he hn le_rfl D.small D.localErr).1,hs ρ,
      fun L hL => ((ht ρ).mass hN he hn hL D.small D.localErr).2⟩
  refine ⟨fun o u ξ => (detected h hu hw 0 n β v k o u true true (realLift ξ)).re,hj,?_⟩
  intro o u ho
  refine ⟨fun ξ => ((ht 0).real_order ho ξ).trans (by linarith [D.localErr,D.mode]),?_⟩
  intro L hL
  rw [list_signal]
  exact (ht 0).signal hN he hm hn hL ho

end Atlas

end Exciton
