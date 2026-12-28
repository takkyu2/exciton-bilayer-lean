module

public import Exciton.CooledResponse
public import Exciton.ComplexCurrent
public import Exciton.Cooling
public import Exciton.Insulator

/-! Ground stiffness is the actual second derivative of the lowest eigenvalue along a physical twist. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Filter Topology
section
open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {p : Bool}
    {K : Op (Mode X)} {z : Source} {β U : ℝ} {A B : E → ℝ} {w : ℂ} {l : E → ℂ}
variable [Fintype E] {m n : ℕ}
theorem canonical_limit (hm : m ≤ Fintype.card X) (hs : Small g Ω U)
    (ha : ∀ i ∈ Ω, |A i| ≤ 1) (hb : ∀ i ∈ Ω, |B i| ≤ 1)
    (hcut : Sections d g Ω A B n)
    (hf : ∀ β s : ℝ, traceAt d 0 (wave d g Ω U β A B s) =
      (Real.exp (β*offset d):ℂ) * Z g m U β (s • A) (s • B)) :
    twice (fun t : ℝ => groundEnergy g m U (t • A) (t • B)) ∧
      Tendsto (fun β => curvature g m U β A B) atTop (𝓝 (groundCurvature g m U A B)) := by
  apply cold_derivatives (F := fun β s => free g m U β (s • A) (s • B))
    (fun β => response d g Ω U β A B) (C := 2 * (Ω.card / 4^n))
    (by positivity) (fun x => free_limit g hm U _ _)
  filter_upwards [eventually_ge_atTop (2000:ℝ),eventually_coldEnough (4 * Fintype.card X)]
    with β hβ hc
  exact ⟨physical_response hm (by linarith) (Real.exp_pos _) (hf β),
    response_disk hs ha hb hβ hc hcut⟩
end

open Orbital Weak Torus Torus.Plateau
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h U β : ℝ} {z : Source}

def groundStiffness {S : ι → ℕ} [∀ i, NeZero (S i)]
    (w : Edge S → ℝ) (m : ℕ) (U : ℝ) (r s : ι → ℝ) :=
  groundCurvature (grid w) m U (seam S (angle S r)) (seam S (angle S s)) /
    (Fintype.card (Point S) : ℝ)

def regularTwist {S : ι → ℕ} [∀ i, NeZero (S i)]
    (w : Edge S → ℝ) (m : ℕ) (U : ℝ) (r s : ι → ℝ) :=
  let F := fun t : ℝ => groundEnergy (grid w) m U
    (t • seam S (angle S r)) (t • seam S (angle S s))
  DifferentiableAt ℝ F 0 ∧ DifferentiableAt ℝ (deriv F) 0

theorem stiffness_limit (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hL : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale)
    {r s : ι → ℝ} (hr : ∀ i, |r i| ≤ 1) (hs : ∀ i, |s i| ≤ 1) :
    let w := repeatCell (period a q) N (pattern a p q 2 h)
    regularTwist w (filling p N) U r s ∧
    Tendsto (fun β => stiffness w (filling p N) U β r s) atTop
      (𝓝 (groundStiffness w (filling p N) U r s)) := by
  let S := fun i => period a q i * N i
  let V := (Fintype.card (Point S):ℝ)
  let w := repeatCell (period a q) N (pattern a p q 2 h)
  have hr' : ∀ i, |scaled S r i| ≤ 1 := scaled_le hr
  have hs' : ∀ i, |scaled S s i| ≤ 1 := scaled_le hs
  have hm := (filling_lt a hpq N).le
  have hc := canonical_limit hm (small_array a ha N hi hh hu)
    (fun i _ => seam_bound S hr' i) (fun i _ => seam_bound S hs' i)
    (array_sections a ha h hL _ _)
    (fun β => array_partition a hpq ha hL h U β _ _ (twist hr').1 (twist hs').1)
  have H (r : ι → ℝ) : angle S r = V • scaled S r := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,scaled,mul_div_cancel₀ _ (by unfold V; positivity)]
  have ht := hc.1.scale V
  dsimp only [regularTwist,stiffness,groundStiffness,groundCurvature,curvature]
  rw [H r,H s,seam_smul,seam_smul]
  simp only [smul_smul]
  refine ⟨⟨ht.1,ht.2.1⟩,?_⟩
  unfold array at ht
  rw [ht.2.2]
  have hw : ∀ β, deriv (deriv (fun t : ℝ => free (grid w) (filling p N) U β
      ((t*V) • seam S (scaled S r)) ((t*V) • seam S (scaled S s)))) 0 =
      V^2 * curvature (grid w) (filling p N) U β
        (seam S (scaled S r)) (seam S (scaled S s)) :=
    fun β => second_scale (free_smooth _ hm U β _ _) V
  apply ((hc.2.const_mul (V^2)).div_const V).congr
  intro β
  exact congrArg (fun t => t/V) (hw β).symm

theorem ground_cluster (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hL : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale)
    (x y : Box (period a q) N) :
    ‖groundG (array a p q N h) (filling p N) U x y‖ ≤
      512 / 4^distance (cell (period a q) N x) (cell (period a q) N y) := by
  apply le_of_tendsto (G_limit _ (filling_lt a hpq N).le U x y).norm
  exact (eventually_ge_atTop (threshold q)).mono fun _ hb =>
    cold_cluster a hp hpq ha hL hi hh hu hb x y

theorem ground_stiffness (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hL : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale)
    {n : ℕ} (hn : ∀ i, n ≤ N i) {r s : ι → ℝ} (hr : ∀ i, |r i| ≤ 1) (hs : ∀ i, |s i| ≤ 1) :
    |groundStiffness (repeatCell _ N (pattern a p q 2 h)) (filling p N) U r s| ≤
      6 * (Fintype.card (Box (period a q) N):ℝ)^2 / 4^n := by
  apply le_of_tendsto (stiffness_limit a hpq ha hL hi hh hu hr hs).2.abs
  exact (eventually_ge_atTop (threshold q)).mono fun _ hb =>
    cold_stiffness a hp hpq ha hL hi hh hu hb hn hr hs

end Exciton.Cold
