module

public import Exciton.MeltRemote
public import Exciton.MeltStep
public import Exciton.MeltFinite
public import Exciton.MatchSides

/-! Choose a small step for every large box, before the filling and temperature are selected. -/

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

open Rime
variable {ρ : Axis d → ℝ} {t : Point N → ℝ} {ξ μ : ℝ} {k : ℕ}

variable {C M V R : ℝ}

def FitsVolume (M : ℝ) :=
  100000 ≤ M ∧ ∀ b : ℝ, 1 ≤ b → 4*b+1 ≤ M →
    (4*b+1)*Real.exp (-M/12) ≤ bendSize (tinyStep M)*area M b

def FitsBox (N : Axis d → ℕ) [∀ i, NeZero (N i)] (c : ℝ) :=
  let M : ℝ := Fintype.card (Point N)
  FitsVolume M ∧ c ≤ M ∧
  ∃ k : ℕ, (∀ b, 6*k+13 ≤ N b) ∧ 8*M^2*fade k ≤ tinyStep M ^ 2/10^25

theorem fit_uniform (d : Bool) (c : ℝ) :
    ∃ l₀ : ℕ, 3 ≤ l₀ ∧ ∀ l ≥ l₀, ∀ [NeZero l], FitsBox (d:=d) (fun _ => l) c := by
  obtain ⟨L,_,ht⟩ := contour_threshold
  obtain ⟨W,hw⟩ := wrap_threshold
  obtain ⟨n,hn⟩ := exists_nat_gt (max 100000 (max L c))
  refine ⟨max 3 (max W n),le_max_left ..,?_⟩
  intro l hl hl'
  let N : Axis d → ℕ := fun _ => l
  let M : ℝ := Fintype.card (Point N)
  have hm : max 100000 (max L c) ≤ M := hn.le.trans (by
    unfold M; exact_mod_cast (show n ≤ l by omega).trans (enough_cells (N:=N) (xDir d)))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  obtain ⟨k,hk,h₅⟩ := hw l (by omega) M (by linarith) (cube_upper (N:=N) (dim_le d) l (fun _ => rfl))
  exact ⟨⟨h₁,ht _ h₃⟩,h₄,k,fun _ => hk,h₅⟩

theorem FitsBox.sample (fit : FitsBox N C) (hg : γ ≤ 1) (hr : 1 ≤ Real.pi*R)
    (hs : 128*(1+Real.pi*R) ≤ γ*Fintype.card (Point N)) :
    SampleStep N γ R (tinyStep (Fintype.card (Point N))) := by
  have hv := fit.1.1
  have hh := has_step hv (by norm_num : (0:ℝ)<1) (by nlinarith [hv])
  have ht : 4*(Real.pi*R)+1 ≤ (Fintype.card (Point N):ℝ) := by
    linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Point N))) hg]
  refine ⟨⟨hs,fit.1.2 _ hr ht,hh.pos,hh.small.trans (by norm_num),hh.sqrt⟩,?_,fit.2.2⟩
  refine ⟨Fintype.card (Point N)^20,?_⟩
  rw [Nat.cast_pow,tinyStep,mul_one_div_cancel (by positivity)]
end Tide
end Atlas
end Exciton
