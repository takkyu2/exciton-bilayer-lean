module

public import Exciton.ViewWindow
public import Exciton.MatchBox

/-! Fix a positive block threshold before choosing any separation or precision. -/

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

end Atlas

open Atlas Torus Filter

theorem matched_proof : MatchedPatterns := by
  intro n hn hn' ω ho hω δ B hδ hB p q inst hp hpq ha
  obtain ⟨d,rfl⟩ : ∃ d : Bool, n = Fintype.card (Axis d) := by
    rcases (show n = 2 ∨ n = 3 by omega) with h|h
    · exact ⟨false,by rw [dimension,h]; decide⟩
    · exact ⟨true,by rw [dimension,h]; decide⟩
  obtain ⟨hy,h₁⟩ := skew_interior hp hpq ha
  let ω₀ := min ω ((1-skew p q)/2)
  let δ₀ := min δ (skew p q)
  have h₀ : 0 < ω₀ := lt_min ho (by linarith)
  have h₀' : ω₀ ≤ ω := min_le_left ..
  have hd : 0 < δ₀ := lt_min hδ hy
  have hs : skew p q ∈ Set.Icc δ₀ (1-2*ω₀) :=
    ⟨min_le_right ..,by linarith [show ω₀ ≤ (1-skew p q)/2 from min_le_right ..]⟩
  obtain ⟨s,ht⟩ := exists_nat_gt (max 8 (1352 * Reservoir.hot ω₀))
  obtain ⟨h₈,ht⟩ := max_lt_iff.mp ht
  have hs₀ : 8 ≤ s := by exact_mod_cast h₈.le
  let : NeZero s := ⟨by omega⟩
  refine ⟨averageFloor s,averageFloor_pos s,?_⟩
  intro j tol htol
  obtain ⟨D⟩ := choose_settings s (physicalRange (xDir d) q j) htol
  have hw : (0:ℝ) < 2 := by norm_num
  have hb : D.b ≤ B*D.b := le_mul_of_one_le_left (by linarith [D.start]) hB.le
  obtain ⟨r,hr,h⟩ := ((eventually_gt_atTop j).and (local_window d hw h₀ (h₀'.trans hω)
    hs₀ ht.le D.start hb hd D.mode D.small)).exists
  let : NeZero r := ⟨by omega⟩
  obtain ⟨Δ,hΔ,hfit⟩ := h
  let U := min Δ Cold.scale
  have hu : 0 < U := lt_min hΔ insulation_proof.1.1
  obtain ⟨⟨u,hu',h₂,hc⟩,_,hw'⟩ := hfit U hu (min_le_left ..)
  let v := min u (insulatorCutoff q)
  have hv : 0 < v := lt_min hu' (insulation_proof.1.2 q)
  have hv' : v ≤ u := min_le_left ..
  have hv'' : v ≤ insulatorCutoff q := min_le_right ..
  have hw'' := hw' v hv (hv'.trans_lt h₂)
  have ht' := alignment (wide hs₀ r) hu hw D hc (hr.trans (many_sites d s r)) hv hv'
  exact ⟨Axis d,inferInstance,inferInstance,rfl,xDir d,side s r,inferInstance,
    motifHop (wide hs₀ r) 2 v,U,v,D.b,hu,min_le_right ..,hv,hv'',D.start,hw'',
    dispersion_proof _ _ _ _ _ hw'', ht'.shrink h₀' (min_le_left ..),
    common_box hp hpq ha hn hn' (xDir d) hv hv'' hu (min_le_right ..) hs ht'⟩

end Exciton
