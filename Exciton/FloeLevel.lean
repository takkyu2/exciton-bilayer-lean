module

public import Exciton.FloeBand

/-! A spatially constant auxiliary source is admissible and survives every gradient projection. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

open Saddle
variable {ξ η τ : ℝ} {φ₀ : Wind N → ℝ} {Φ : ℝ → Wind N → ℝ} {C : ℝ → ℝ}

abbrev sourceSlot (ι : Type) : Slot ι := .inr (.inr false)

def sourceLine (N : ι → ℕ) : ℝ →ₗ[ℝ] Wind N where
  toFun t := pack fun _ k => if k = sourceSlot ι then t/10^10 else 0
  map_add' x y := by
    apply wind_ext
    intro k i
    simp only [col_add,col_pack]
    split <;> ring
  map_smul' t x := by
    apply wind_ext
    intro k i
    simp only [RingHom.id_apply,col_smul,col_pack,smul_eq_mul]
    split <;> ring

def cleared (p : Wind N) := ∀ x, col p (sourceSlot ι) x = 0

omit [Fintype ι] [∀ i, NeZero (N i)] in
@[simp] theorem col_sourceLine (N : ι → ℕ) (t : ℝ) (k : Slot ι) (x : Point N) :
    col (sourceLine N t) k x = if k = sourceSlot ι then t/10^10 else 0 := rfl

theorem norm_sourceLine (N : ι → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :
    ‖sourceLine N t‖^2 = Fintype.card (Point N) * (t/10^10)^2 := by
  simp [wind_norm,ite_pow]

theorem norm_sourceLine_add (hp : cleared p) (t : ℝ) :
    ‖sourceLine N t + p‖^2 = ‖sourceLine N t‖^2 + ‖p‖^2 := by
  simp only [wind_norm,col_add,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => ?_
  by_cases hk : k = sourceSlot ι
  · subst k; rw [hp x,add_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  simp [hk]

theorem whole_sourceLine (A : ι → ℝ) (N : ι → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :
    whole A N (sourceLine N t) = sourceLine N t := by
  apply whole_fix
  simp [divg,bd,mainCol,sourceSlot]

omit [∀ i, NeZero (N i)] [Fintype ι] in
theorem closed_sourceLine (A : ι → ℝ) (x : Point N) (t : ℝ) : ClosedAt A (sourceLine N t) x := by
  simp [ClosedAt,fd,mainCol]

theorem allow_sourceLine (A : ι → ℝ) (c : Row F → Point N) (t : ℝ) :
    Admissible A c (genAt F) (sourceLine N t) := fun _ x _ => closed_sourceLine A x t

omit [∀ i, NeZero (N i)] in
theorem cleared_total (A : ι → ℝ) (Λ : ℝ) (e : Row F → Edges N) (σ : Row F → Label)
    (t : Pinned N ℝ) :
    cleared (Bath.total (shifts A Λ F e) σ + pinnedMap N A Λ t) := by
  intro x
  let D : Wind N →ₗ[ℝ] ℝ :=
    ⟨⟨fun p => col p (sourceSlot ι) x,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  change D (Bath.total (shifts A Λ F e) σ + pinnedMap N A Λ t) = 0
  rw [map_add,Bath.total,map_sum,pinnedMap_apply]
  suffices (∑ i, D (shifts A Λ F e i (σ i))) = 0 by rw [this,zero_add]; rfl
  refine sum_eq_zero fun i _ => ?_
  rcases σ i with _|(_|_)
  · exact map_zero D
  · rw [shifts,signed,map_neg]; exact neg_zero
  rfl

end Exciton.Boreas.Vortex
