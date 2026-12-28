module

public import Exciton.VortFuse

/-! The exact four-way positive mixture of two ternary factors. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {B : ℕ} {D R : ℝ} {P Q S : Packet N}

def triSum (P : Packet N) (f : Raw N → ℝ) (x : Raw N) :=
  f x + Real.exp P.fee * (f (x+P.val) + f (x-P.val))

def readout : List (Packet N) → (Raw N → ℝ) → Raw N → ℝ
  | [], f => f
  | P::L, f => triSum P (readout L f)

def blend (a b c d : ℝ) := (a+b+c+d)/4

variable {L M F : List (Packet N)}

section
omit [DecidableEq ι] [∀ i, NeZero (N i)] [Fintype ι]

theorem triSum_comm (P Q : Packet N) (f : Raw N → ℝ) :
    triSum P (triSum Q f) = triSum Q (triSum P f) := by
  funext v
  simp only [triSum,add_right_comm v P.val Q.val,add_sub_right_comm v P.val Q.val,
    add_sub_right_comm v Q.val P.val,sub_right_comm v P.val Q.val]
  ring

theorem readout_perm (h : L.Perm M) (f : Raw N → ℝ) : readout L f = readout M f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [readout,readout,ih]
  | swap => exact triSum_comm _ _ _
  | trans _ _ ih ih' => exact ih.trans ih'

theorem readout_append (L M : List (Packet N)) (f : Raw N → ℝ) :
    readout (L++M) f = readout L (readout M f) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.cons_append,readout,readout,ih]

end

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
set_option maxHeartbeats 600000 in
theorem triSum_fuse (P Q : Packet N) (n : ℕ) (x y : Point N) (f : Raw N → ℝ) (v) :
    triSum P (triSum Q f) v =
      blend (triSum (P.keep y) f v) (triSum (Q.keep x) f v)
        (triSum (P.fuse Q n) f v) (triSum (P.fuse Q.flip n) f v) := by
  have h₁ : v - (P.val + Q.val) = v - P.val - Q.val := by abel
  have h₂ : v - (P.val + -Q.val) = v - P.val + Q.val := by abel
  have h₃ : v + (P.val + -Q.val) = v + P.val - Q.val := by abel
  simp only [blend,triSum,Packet.keep,Packet.fuse,Packet.flip,Real.exp_add,
    Real.exp_log (by norm_num : (0:ℝ)<4),h₁,h₂,h₃,← add_assoc v P.val Q.val]
  ring

inductive Mixture (W : List (Packet N) → Prop) : List (Packet N) → Prop where
  | leaf {L : List (Packet N)} (h : W L) : Mixture W L
  | perm {L M : List (Packet N)} (e : L.Perm M) (h : Mixture W M) : Mixture W L
  | equal {L M : List (Packet N)} (e : ∀ f, readout L f = readout M f) (h : Mixture W M) : Mixture W L
  | step {L : List (Packet N)} {P Q : Packet N} {x y : Point N} {n : ℕ}
      (ha : Mixture W (P.keep y::L)) (hb : Mixture W (Q.keep x::L))
      (hc : Mixture W (P.fuse Q n::L)) (hd : Mixture W (P.fuse Q.flip n::L)) :
      Mixture W (P::Q::L)

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem Mixture.nonneg {W : List (Packet N) → Prop} (h : Mixture W L)
    (f : Raw N → ℝ) (v) (hw : ∀ M, W M → 0 ≤ readout M f v) :
    0 ≤ readout L f v := by
  induction h with
  | leaf h => exact hw _ h
  | perm e _ ih => rwa [readout_perm e]
  | equal e _ ih => rwa [e]
  | @step L P Q x y n _ _ _ _ ha hb hc hd =>
    rw [readout,readout,triSum_fuse P Q n x y]
    exact div_nonneg (add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd) (by norm_num)

end Exciton.Boreas.Vortex
