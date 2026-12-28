module

public import Exciton.CoveStable
public import Exciton.GaleDeficit

/-! The real potential is constant modulo one outside a remote defect. -/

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
variable {ξ η : ℝ} {φ₀ : Wind N → ℝ} {Φ : ℝ → Wind N → ℝ} {C : ℝ → ℝ}
    {x₀ y₀ : Point N}


variable {u : Point N → ℝ} {q : Faces N} {b₀ : Edges N} {z₀ : Lines N} {b₁ : Point N → ι → ℝ}

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem remote_coordinate (hd : Fintype.card ι = 2) (hx : gap m ≤ distance o x) :
    ∃ i, rad m+1 < Plane.rad (x i-o i) := by
  by_contra! hu
  have h : distance o x ≤ ∑ _ : ι, (rad m+1) := sum_le_sum fun i _ => hu i
  rw [sum_const,card_univ,hd,smul_eq_mul] at h
  have := rad_pos m
  have := gap_big m
  omega

theorem remote_integer (hd : Fintype.card ι = 2) (hw : regular N)
    (hx : gap m ≤ distance o x) (hy : gap m ≤ distance o y)
    (hu : ∀ i, boxed o (rad m) ((castLines z₀ + delta u) i)) :
    ∃ k : ℤ, u x - u y = k := by
  let f : Point N → AddCircle (1:ℝ) := fun x => ↑(u x)
  have hb (j) : boxed o (rad m) (delta f j) := by
    intro t i hi
    have he := hu j t i hi
    change (z₀ j t:ℝ) + (u (t+Torus.unit N j) - u t) = 0 at he
    rw [delta,diff]
    unfold f
    rw [← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
    refine ⟨-z₀ j t,?_⟩
    rw [zsmul_eq_mul,Int.cast_neg,mul_one]
    linarith only [he]
  have hf : fits N (rad m) := by
    intro i
    have := hw i
    have := distance_sum o x
    have := rad_pos m
    have := gap_big m
    omega
  obtain ⟨i,j,hij⟩ := axes (le_of_eq hd.symm)
  obtain ⟨g,hg,hg'⟩ := (closed_delta f).compact hf hb hij
  have hz (i : ι) : diff i (f-g) = 0 := by
    rw [diff_sub]
    exact sub_eq_zero.mpr (congrFun hg i).symm
  obtain ⟨a,ha⟩ := remote_coordinate hd hx
  obtain ⟨b,hb'⟩ := remote_coordinate hd hy
  have he := diff_const hz x y
  simp only [Pi.sub_apply,hg' x a ha,hg' y b hb',sub_zero] at he
  have he' : (↑(u x-u y) : AddCircle (1:ℝ)) = 0 := by rw [AddCircle.coe_sub]; exact sub_eq_zero.mpr he
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp he'
  exact ⟨k,by simpa only [zsmul_eq_mul,mul_one] using hk.symm⟩

end Exciton.Boreas.Vortex
