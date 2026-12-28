module

public import Exciton.ChorusPairs
public import Exciton.Samples

/-! Extract one physical pair in the two prescribed cells without an additive error. -/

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

def contrastPrice (d : Bool) (s r : ℕ) (κ : ℝ) :=
  κ^2 * (Fintype.card (Wood d s r):ℝ)^2

omit [NeZero s] [NeZero r] in
theorem price_pos (d : Bool) (s r : ℕ) (hκ : 0 < κ) : 0 < contrastPrice d s r κ := by
  have : Nonempty (Wood d s r) := ⟨stem none⟩
  have h₁ := Fintype.card_pos (α:=Wood d s r)
  unfold contrastPrice
  positivity

include hN hu in
omit [NeZero r] in
theorem contrast_seed (hm : m₀ ≤ Fintype.card (Sites s r N)) (hb : 0 ≤ β) (hκ : 0 < κ)
    (v : ℝ) (o u : Point N) (b c : Bool) :
    ∃ i j, cell (side s r) N i = o ∧ cell (side s r) N j = u ∧
      contrast h w U β v κ m₀ o u b c / contrastPrice d s r κ ≤
        (G (grid (specimen h w v N)) m₀ U β 0 i j).re := by
  have hg : Proper (grid (specimen h w v N)) :=
    Torus.proper (fun i => (hN i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (side s r i)))) _
  let g (x : Wood d s r × Wood d s r) :=
    (G (grid (specimen h w v N)) m₀ U β 0 (treePoint h o b x.1) (treePoint h u c x.2)).re
  have hl (x : Wood d s r × Wood d s r) : 0 ≤ g x :=
    (G_real hg hm hu.le hb 0 _ _).2
  obtain ⟨⟨i,j⟩,_,hij⟩ := exists_max_image univ g
    ⟨(root d s r,root d s r),mem_univ _⟩
  refine ⟨treePoint h o b i,treePoint h u c j,cell_treePoint h _ _ _,cell_treePoint h _ _ _,
    (div_le_iff₀ (price_pos d s r hκ)).mpr ?_⟩
  have ht (x y : Wood d s r) : tint x * tint y * g (x,y) ≤ g (i,j) := by
    refine le_trans (mul_le_of_le_one_left (hl (x,y)) ?_) (hij _ (mem_univ _))
    rcases tint_sign x with hx|hx <;> rcases tint_sign y with hy|hy <;> norm_num [hx,hy]
  unfold contrast
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun x _ =>
    sum_le_sum (s:=univ) fun y _ => ht x y) (sq_nonneg κ)).trans_eq ?_
  simp only [contrastPrice,sum_const,card_univ,nsmul_eq_mul]
  change _ = g (i,j) * _
  ring

end Atlas

end Exciton
