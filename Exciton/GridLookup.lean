module

public import Exciton.GridPack

/-! The mirror coordinates enumerate the entire cell once. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

omit [NeZero s] [NeZero r] in
theorem read_bound (a : Cell d s r) (i : Axis d) :
    -reach s r ≤ readAt a i ∧ readAt a i ≤ reach s r + if i.val = .y then 1 else 0 := by
  have ht : (a i).val < side s r i := (a i).val_lt
  have hs := side_int s r i
  unfold readAt
  generalize (if i.val = .y then (1:ℤ) else 0) = h at hs ⊢
  omega

omit [NeZero s] [NeZero r] in
theorem pack_injective : Function.Injective (pack (d:=d) (s:=s) (r:=r)) := by
  rintro ⟨b,⟨p,hp⟩⟩ ⟨u,⟨q,hq⟩⟩ he
  have ha (i : Axis d) := congrArg (fun a => readAt a i) he
  simp only [read_pack] at ha
  have hy : across b p = across u q := ha (yDir d)
  have ht := hp.2.1
  have hu := hq.2.1
  have hc : b = u ∧ p.y = q.y := by
    cases b <;> cases u <;> simp [across] at hy ⊢ <;> omega
  refine Prod.ext hc.1 (Subtype.ext (Spot.ext (ha (xDir d)) hc.2 ?_))
  cases d
  · exact (hp.2.2.2.2 rfl).trans (hq.2.2.2.2 rfl).symm
  exact ha ⟨.z,.inr rfl⟩

def depth (t : ℤ) := if 0 < t then t-1 else -t

def outZ (a : Cell d s r) : ℤ :=
  if h : d=true then readAt a ⟨.z,.inr h⟩ else 0

def spotAt (a : Cell d s r) : Spot :=
  ⟨readAt a (xDir d),depth (readAt a (yDir d)),outZ a⟩

omit [NeZero s] [NeZero r] in
theorem spot_fits (a : Cell d s r) : Fits d s r (spotAt a) := by
  have hx := read_bound a (xDir d)
  have hy := read_bound a (yDir d)
  simp [xDir,yDir] at hx hy
  have hh := extent s r
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [spotAt,xDir,abs_eq_max_neg]; omega
  · simp [spotAt,yDir,depth]; split <;> omega
  · simp [spotAt,yDir,depth]; split <;> omega
  · change |outZ a| ≤ _
    unfold outZ; split
    next h =>
      have hz := read_bound a ⟨.z,.inr h⟩
      simp at hz
      rw [abs_eq_max_neg]
      omega
    simpa using hh
  intro hd
  simp [spotAt,outZ,hd]

def unpack (a : Cell d s r) : Full d s r :=
  (decide (0 < readAt a (yDir d)),⟨spotAt a,spot_fits a⟩)

omit [NeZero s] [NeZero r] in
theorem pack_unpack (a : Cell d s r) : pack (unpack a) = a := by
  apply cell_equal
  rintro ⟨i,hi⟩
  rw [read_pack]
  cases i
  · rfl
  · simp [ordinate,unpack,spotAt,across,depth,yDir]
    split <;> omega
  have hh : d=true := hi.resolve_left (by simp)
  simp [ordinate,unpack,coord,spotAt,outZ,hh]

def lookup (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] : Full d s r ≃ Cell d s r :=
  ⟨pack,unpack,fun _ => pack_injective (pack_unpack _),pack_unpack⟩

instance fullFinite (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] : Fintype (Full d s r) :=
  Fintype.ofEquiv _ (lookup d s r).symm

end Atlas

end Exciton
