module

public import Exciton.TwinDual
public import Exciton.GaleEval

/-! Square averages at the scales of the harmonic estimates. -/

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

open Real
variable {c₀ : Point N} {f : Point N → ℝ} {G : ℕ → Finset (Point N)}

variable [DecidableEq I] {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}



variable {x₀ y₀ : Point N} {W : Finset (Point N)} {k₀ : ℕ}

variable {e d : ℕ} {τ : ℝ} {P : Wind N → ℂ}

variable {C : ℝ}
open Vortex

def window2 (N : ι → ℕ) (n : ℕ) : Finset (Point N) :=
  univ.image fun z : ι → Fin (rad n) => fun i => ((z i).val : ZMod (N i))

def read2 (n : ℕ) (u : Point N → ℝ) (x : Point N) :=
  (∑ z ∈ window2 N n, u (z+x)) / (rad n:ℝ)^2

omit [∀ i, NeZero (N i)] in
theorem window2_card (hd : Fintype.card ι = 2) (hn : ∀ i, rad n ≤ N i) :
    ((window2 N n).card:ℝ) = (rad n:ℝ)^2 := by
  have hi : Function.Injective (fun z : ι → Fin (rad n) => fun i =>
      ((z i).val : ZMod (N i))) := by
    intro x y he
    funext i
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt ((x i).isLt.trans_le (hn i)),
      ZMod.val_natCast_of_lt ((y i).isLt.trans_le (hn i))] using congrArg ZMod.val (congrFun he i)
  rw [window2,card_image_of_injective _ hi,card_univ,Fintype.card_fun,Fintype.card_fin,hd]
  push_cast
  rfl

omit [∀ i, NeZero (N i)] in
theorem window2_radius (hd : Fintype.card ι = 2) (hx : x ∈ window2 N n) (y : Point N) :
    distance y (x+y) ≤ 2*rad n := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  unfold distance
  simp only [Pi.add_apply,add_sub_cancel_right]
  refine le_trans (sum_le_card_nsmul _ _ (rad n) (fun i _ => (rad_cast _).trans (z i).isLt.le)) ?_
  simp [hd]


omit [∀ i, NeZero (N i)] in
theorem read2_zero (u : Point N → ℝ) (x : Point N) : read2 0 u x = u x := by
    have hb : window2 N 0 = {0} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_image.mpr ⟨fun _ => ⟨0,by simp [rad]⟩,mem_univ _,by ext i; simp⟩,?_⟩
      intro z hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      funext i
      simp [rad]
    simp [read2,hb,rad]

omit [∀ i, NeZero (N i)] in
theorem read2_switch (m n : ℕ) (u : Point N → ℝ) (x : Point N) :
    read2 m (read2 n u) x = read2 n (read2 m u) x := by
  simp only [read2,← sum_div,div_div]
  rw [sum_comm,mul_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [add_left_comm]

end Exciton.Boreas
