module

public import Exciton.VortProcess

/-! Single-site data on an arbitrary torus and the first scale covering the torus. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {B : ℕ} {D R : ℝ} {P Q S : Packet N}

variable {F G : List (ℕ × Packet N)} {L M : List (Packet N)} {W : List (Packet N) → Prop}

theorem first_scale (w : ℕ) : ∃ n, w ≤ 256*scale n := by
  refine ⟨w,?_⟩
  have ha : w < scale w := by
    induction w with
    | zero => decide
    | succ w ih => rw [scale_succ]; omega
  omega

def lastStage (N : ι → ℕ) := Nat.find (first_scale (∑ i, N i))

omit [DecidableEq ι] in
theorem last_covers (N : ι → ℕ) [∀ i, NeZero (N i)] : covers N (lastStage N) := by
  intro x y
  refine le_trans ?_ (Nat.find_spec (first_scale (∑ i, N i)))
  exact sum_le_sum fun i _ => (min_le_left _ _).trans (y i-x i).val_lt.le

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem before_last (h : n < lastStage N) : 256*scale n < ∑ i, N i :=
  lt_of_not_ge (Nat.find_min (first_scale (∑ i, N i)) h)

theorem different (h : x ≠ y) : 0 < distance x y := by
  by_contra! he
  have ht := Spread.shortest (fun _ => 0) x y
  rw [show distance x y = 0 by omega] at ht
  cases ht
  exact (h rfl).elim

theorem seeded (hd : Fintype.card ι ≤ 3) (hb : 32 ≤ B)
    (I : List (Point N)) (hI : I.Nodup)
    (u : Point N → Raw N) (a : Point N → ℕ) (f : Point N → ℝ)
    (hu : ∀ x ∈ I, ∀ y, y ≠ x → (u x).1 y = 0 ∧ (u x).2 y = 0)
    (hs : ∀ x ∈ I, ∀ y i, |(u x).2 y i| ≤ R)
    (hm : ∀ x ∈ I, 1 ≤ mag (u x).1+a x)
    (hf : ∀ x ∈ I, f x ≤ 100*(↑(mag (u x).1+a x:ℕ):ℝ) - D*a x) :
    Mixture (Final B (lastStage N) D R)
      (I.map fun x => seed x (u x) (a x) (f x)) := by
  refine decompose hd hb (last_covers N) ?_ ?_
  · intro P hP
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hP
    exact seed_good _ _ _ _ _ (hu _ hx) (hs _ hx) (hm _ hx) (hf _ hx)
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ (show I.Pairwise (· ≠ ·) from hI)
  intro x y h
  simpa [seed,Packet.all,apart] using different h

section
omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)]

theorem readout_sub (L : List (Packet N)) (f g : Raw N → ℝ) (c : ℝ) (v) :
    readout L (fun x => f x - c*g x) v = readout L f v - c * readout L g v := by
  induction L generalizing v with
  | nil => rfl
  | cons P L ih =>
    simp only [readout,triSum,ih]
    ring

end

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem Mixture.bound (h : Mixture W L) (f g : Raw N → ℝ) (c : ℝ) (v)
    (hw : ∀ M, W M → c * readout M g v ≤ readout M f v) :
    c * readout L g v ≤ readout L f v := by
  rw [← sub_nonneg,← readout_sub]
  exact h.nonneg _ _ fun M he => by rw [readout_sub]; exact sub_nonneg.mpr (hw M he)

end Exciton.Boreas.Vortex
