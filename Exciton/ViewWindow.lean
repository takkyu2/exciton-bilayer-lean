module

public import Exciton.ViewSector

/-! Prove a common physical and angular statement with the calibration fixed across all tori. -/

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

theorem alignment (D : SettingsFor s R tol) {B u : ℝ}
    (hc : LocalWindow d h hu hw ω D.b (B*D.b) δ₀ D.γ u)
    (hn : n < howMany d s r) (hv : 0 < v) (hv' : v ≤ u) :
    AlignmentWindow (side (d:=d) s r) (motifHop h w v) U v ω δ₀ B
      (averageFloor s) tol D.b R n := by
  obtain ⟨M,hM⟩ := exists_nat_gt (roomSize d s r / D.γ)
  refine ⟨howMany d s r,angleMesh d r,M,hn,NeZero.pos _,listColor d s r,unit_color d s r,?_⟩
  intro a ha y hy
  obtain ⟨F,_,_,hf,hk,hk',ht⟩ := hc a ha y hy
  let k := (motif d).transverse s r hw hu a F
  let J : Axis d → ℝ := faceTotal h hu hw a k
  have hp : 0 < a := zero_lt_one.trans_le (D.start.trans ha.1)
  have hj (i) : strengthScale s a ≤ J i := (face_total_bounds h hu hw hf hp.le i).1
  refine ⟨J,k,fun i => (D.stiff a ha.1).trans (hj i),?_,hk,scaled_sites d s r hk hk',?_⟩
  · intro i j
    have hl : 0 ≤ strengthScale s a := by unfold strengthScale; positivity
    exact (single_le_sum (f:=J) (fun k _ => hl.trans (hj k)) (mem_univ i)).trans
      ((face_sum h hu hw hf hp.le).trans (mul_le_mul_of_nonneg_left (hj j) (by norm_num)))
  intro N inst hN he hcard
  refine ⟨listSite h,fun o => ⟨list_injective h o,fun i => cell_treePoint h o _ _⟩,?_⟩
  intro β hb hβ V m hm hy'
  obtain ⟨m',hm',hx⟩ := above_half hm hy'
  have hroom : roomSize d s r ≤ D.γ*Fintype.card (Point N) := by
    rw [mul_comm]
    exact (div_le_iff₀ D.mode).mp (hM.le.trans (by exact_mod_cast hcard))
  have hh := ht N hN he hroom v β hv hv' hβ m' hx
  refine make_visible h hu hw hN D ha.1 he hf hk hk'
    (fun ρ => (hh ρ).2) ?_ ?_ hm hb.le hm'
  · intro ρ
    obtain ⟨δ',K,ε,η,hf',hs⟩ := (hh ρ).1
    exact (hf'.mixture hN hs).mono D.globalErr
  obtain ⟨δ',K,ε,η,hf',hs⟩ := (hh 0).1
  exact hf'.joint_angles hN hs D.small D.globalErr true true

theorem many_sites (d : Bool) (s r : ℕ) : r < howMany d s r := by
  unfold howMany Wood Site Node
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_option,arm_count,leaf_count]
  have hp : 0 < Fintype.card (Arm d) := Fintype.card_pos
  have hh := Nat.le_mul_of_pos_left (2*r) hp
  omega

end Atlas

end Exciton
