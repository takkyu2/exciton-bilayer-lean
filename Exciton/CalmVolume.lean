module

public import Exciton.CalmOrder

/-! An alignment lower bound for an ordinary unsigned sum, with a prefactor uniform in the tree size. -/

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

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}

open Defect
variable {L m₀ : ℕ} {θ₀ : Point N → ℂ}

variable {m : ℕ} {ξ χ : Point N → ℝ}

def observedSum (h : Wide s r) (w U β v : ℝ) (m : ℕ) (o u : Point N) (b c : Bool) :=
  ∑ x : Wood d s r, ∑ y : Wood d s r,
    (G (grid (specimen h w v N)) m U β 0 (treePoint h o b x) (treePoint h u c y)).re

def amplitudeBound (s : ℕ) := (4 * (4*(s:ℝ)+1))^2

theorem positive_amplitude (s : ℕ) : 0 < amplitudeBound s := by
  unfold amplitudeBound
  positivity

omit [NeZero s] [NeZero r] in
theorem wood_size (d : Bool) (s r : ℕ) :
    Fintype.card (Wood d s r) ≤ (4*s+1) * Fan.count (Arm d) r := by
  unfold Wood Site Node
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_option,
    arm_count,leaf_count,len,Fan.count]
  have he := Nat.zero_le (4*s)
  nlinarith

omit [NeZero s] [NeZero r] in
theorem price_upper (d : Bool) (s r : ℕ) (hk : 0 < κ)
    (hk' : κ * Fan.count (Arm d) r ≤ 4) :
    contrastPrice d s r κ ≤ amplitudeBound s := by
  rw [contrastPrice,← mul_pow,amplitudeBound]
  have hw : (Fintype.card (Wood d s r):ℝ) ≤ (4*(s:ℝ)+1)*Fan.count (Arm d) r :=
    by exact_mod_cast wood_size d s r
  apply pow_le_pow_left₀ (by positivity)
  apply (mul_le_mul_of_nonneg_left hw hk.le).trans
  rw [mul_left_comm,mul_comm (4*(s:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right hk' (by positivity)

include hN hu in
omit [NeZero r] in
theorem unsigned (hm : m ≤ Fintype.card (Sites s r N)) (hb : 0 ≤ β)
    (v κ : ℝ) (o u : Point N) (b c : Bool) :
    contrast h w U β v κ m o u b c ≤ κ^2 * observedSum h w U β v m o u b c := by
  have hg : Proper (grid (specimen h w v N)) :=
    Torus.proper (fun i => (hN i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (side s r i)))) _
  unfold contrast observedSum
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) (sq_nonneg κ)
  apply mul_le_of_le_one_left (G_real hg hm hu.le hb 0 _ _).2
  rcases tint_sign x with hx|hx <;> rcases tint_sign y with hy|hy <;> norm_num [hx,hy]

include hN hu in
omit [NeZero r] in
theorem unsigned_density (hm : m ≤ Fintype.card (Sites s r N)) (hb : 0 ≤ β)
    (hk : 0 < κ) (hk' : κ * Fan.count (Arm d) r ≤ 4) {o u : Point N} {b c : Bool}
    (hc : 1/2 ≤ contrast h w U β v κ m o u b c) :
    (1 / (2*amplitudeBound s)) * (Fintype.card (Wood d s r):ℝ)^2 ≤
      observedSum h w U β v m o u b c := by
  have ht := hc.trans (unsigned h hN (hu:=hu) hm hb v κ o u b c)
  have ha := positive_amplitude s
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  refine le_trans ?_ ht
  have hh := price_upper d s r hk hk'
  unfold contrastPrice at hh
  field_simp
  linarith

end Atlas

end Exciton
