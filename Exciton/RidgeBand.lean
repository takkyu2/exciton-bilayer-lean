module

public import Exciton.RidgeMark

/-! Round local masks which are constant on all previously integrated stars. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}


def masks (π₀ : Point N → Point N) (o : Point N) (j : ℕ) :=
  univ.filter (fun x => distance o (π₀ x) ≤ 2*rad j)

theorem masks_mem : x ∈ masks π₀ o m ↔ distance o (π₀ x) ≤ 2*rad m := by simp [masks]

theorem Stamp.band (h : Stamp S π₀ n Y₀) (ho : o ∈ Y₀) : Band o (masks π₀ o) := by
  intro j
  constructor
  · intro x hx
    have he := h.far _ ho x
    apply masks_mem.mpr
    have := tri o x (π₀ x)
    have := mem_ball.mp hx
    omega
  intro x hx
  apply mem_ball.mpr
  have he := h.far _ ho x
  have ht := tri o (π₀ x) x
  rw [rev (π₀ x)] at ht
  have := masks_mem.mp hx
  omega

theorem Same.cut (hs : Same S π₀) (o : Point N) (m : ℕ) : Cut S (masks π₀ o m) := by
  intro x hx i
  simp only [masks_mem,(hs x hx i).1,(hs x hx i).2,and_self]

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem Same.flat (hs : Same S π₀) (v : Point N → ℝ) : Flat S (v ∘ π₀) :=
  fun x hx i => ⟨congrArg v (hs x hx i).1,congrArg v (hs x hx i).2⟩

theorem Same.bonus (hs : Same S π₀) (o : Point N) (m : ℕ) :
    Flat S (Boreas.bonus (masks π₀ o) m) := by
  induction m with
  | zero => exact fun _ _ _ => ⟨rfl,rfl⟩
  | succ m ih =>
    intro x hx i
    simp only [Boreas.bonus,(ih x hx i).1,(ih x hx i).2,masks_mem,(hs x hx i).1,
      (hs x hx i).2,and_self]

theorem Same.escape (hs : Same S π₀) (o : Point N) (m : ℕ) (hu : Flat S u) :
    Flat S (Boreas.escape u (masks π₀ o) m) := by
  apply Flat.inv
  intro x hx i
  have he := hs.bonus o m x hx i
  simp only [focus,(hu x hx i).1,(hu x hx i).2,he.1,he.2,and_self]

end Exciton.Boreas
