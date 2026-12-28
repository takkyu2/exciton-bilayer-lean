module

public import Exciton.VortSuite

/-! The empty or singleton remainder as a finite sum with a distinguished zero label. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {B k : ℕ} {D R Λ : ℝ} {A : ι → ℝ} {P : Packet N}
variable {b : Edges N} {u : Point N → ι → ℝ}
variable {F G H : List (ℕ × Packet N)} {L M : List (Packet N)} {Q : Packet N}
    {f : Raw N → ℝ} {v : Raw N} {q : Faces N}

variable {c : Row F → Point N} {e : Row F → Edges N}

variable {J : Type} [Fintype J] {a : ι}

open Real


structure Tail (L : List (Packet N)) (J : Type) [Fintype J] where
  base : J
  small : Fintype.card J ≤ 3
  raw : J → Raw N
  edge : J → Edges N
  fee : J → ℝ
  integer : ∀ j, represents (raw j).1 (edge j)
  zero : raw base = 0
  zeroEdge : edge base = 0
  zeroFee : fee base = 0
  packet : ∀ j, j ≠ base → ∃ P ∈ L, (raw j = P.val ∨ raw j = -P.val) ∧ fee j = P.fee
  sum : ∀ f : Raw N → ℝ, readout L f 0 = ∑ j, exp (fee j) * f (raw j)

section
omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)]

theorem tri_sum (P : Packet N) (f : Raw N → ℝ) (x : Raw N) :
    triSum P f x = ∑ t : Label, exp (bias P.fee t) * f (x+signed P.val t) := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [triSum,bias,signed,add_zero,exp_zero,one_mul,sub_eq_add_neg]
  ring

theorem signed_pair {E H : Type} [AddCommGroup E] [AddCommGroup H] (x : E × H)
    (t : Label) : signed x t = (signed x.1 t,signed x.2 t) := by
  rcases t with _|(_|_) <;> rfl

end

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem represents_zero : represents (0 : Faces N) 0 :=
  ⟨0,0,by ext; simp [curl],by ext; simp [castLines,delta,diff]⟩

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem represents.signed (h : represents q b) (t : Label) :
    represents (Vortex.signed q t) (Vortex.signed b t) := by
  rcases t with _|(_|_)
  · exact represents_zero
  · exact h.neg
  exact h

def Tail.nil (N : ι → ℕ) : Tail ([] : List (Packet N)) Unit where
  base := ()
  small := by simp
  raw := 0
  edge := 0
  fee := 0
  integer _ := represents_zero
  zero := rfl
  zeroEdge := rfl
  zeroFee := rfl
  packet _ hj := (hj (Subsingleton.elim ..)).elim
  sum f := by simp [readout]

def Tail.one (P : Packet N) (u : Lines N) (hu : curl u = P.val.1) : Tail [P] Label where
  base := none
  small := by simp [Label]
  raw := signed P.val
  edge := signed (castLines u)
  fee := bias P.fee
  integer j := by
    rw [signed_pair,← hu]
    exact (represents.int u).signed j
  zero := rfl
  zeroEdge := rfl
  zeroFee := rfl
  packet j hj := by
    rcases j with _|(_|_)
    · exact (hj rfl).elim
    · exact ⟨P,by simp,.inr rfl,rfl⟩
    exact ⟨P,by simp,.inl rfl,rfl⟩
  sum f := by rw [readout,readout,tri_sum]; simp

theorem Ready.tail (h : Ready B D R F L) :
    ∃ (J : Type) (_ : Fintype J), Nonempty (Tail L J) := by
  cases L with
  | nil => exact ⟨Unit,inferInstance,⟨Tail.nil N⟩⟩
  | cons P L =>
    have hl := h.short
    have he : L = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst L
    obtain ⟨u,hu⟩ := h.allowed P (by simp)
    exact ⟨Label,inferInstance,⟨Tail.one P u hu⟩⟩

end Exciton.Boreas.Vortex
