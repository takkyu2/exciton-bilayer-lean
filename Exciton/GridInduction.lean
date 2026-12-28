module

public import Exciton.GridPlan

/-! From induced components to an exact bijection of physical edges. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 512

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

structure Induced (I : Island (Cell d s r) U) (w : ℝ) : Prop where
  route : ∀ m, ∃ i, follows (I.p (I.f.src m)) (I.p (I.f.dst m)) i
  amp : ∀ m, I.f.amp m = w
  unique : ∀ m n, I.f.src m = I.f.src n → I.f.dst m = I.f.dst n → m=n
  fill : ∀ x y i, follows (I.p x) (I.p y) i → nextTo I.f x y

omit [NeZero s] [NeZero r] in
theorem Induced.forward {I : Island (Cell d s r) U} (A : Induced I w)
    {x y : I.X} {i : Axis d} (he : follows (I.p x) (I.p y) i) :
    ∃ m, I.f.src m=x ∧ I.f.dst m=y := by
  obtain ⟨m,hm⟩ := A.fill x y i he
  obtain ⟨j,hj⟩ := A.route m
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨m,rfl,rfl⟩
  exact (road_order ((arc _).mp he) ((arc _).mp hj)).elim

namespace Induced
variable {T : Type} [DecidableEq T] [Fintype T] {D : Layout T (Cell d s r) U}

def tiling (A : ∀ a, Induced (D.piece a) w) : Tile.Tiling D w where
  edge m := (D.dense.src m,((A m.1).route m.2).choose)
  src _ := rfl
  dst m := ((A m.1).route m.2).choose_spec.2
  amp m := (A m.1).amp m.2
  inj := by
    rintro ⟨a,m⟩ ⟨b,n⟩ he
    have hs : (D.piece a).p ((D.piece a).f.src m) = (D.piece b).p ((D.piece b).f.src n) :=
      (Prod.mk.inj he).1
    have hh : a = b :=
      (D.label_p _ _).symm.trans ((congrArg D.label hs).trans (D.label_p _ _))
    subst b
    have hd := (((A a).route m).choose_spec.2).symm.trans
      ((congrArg tip he).trans ((A a).route n).choose_spec.2)
    exact congrArg (fun n => (⟨a,n⟩ : D.Strong)) ((A a).unique m n ((D.piece a).injective hs) ((D.piece a).injective hd))
  covers := by
    rintro ⟨z,i⟩
    constructor
    · rintro ⟨he,hz⟩
      let a := D.label z
      obtain ⟨x,hx⟩ := (D.range a z).mpr rfl
      obtain ⟨y,hy⟩ := (D.range a (tip (z,i))).mpr hz
      have hf : follows ((D.piece a).p x) ((D.piece a).p y) i := by
        rw [hx,hy]; exact ⟨he,rfl⟩
      obtain ⟨m,rfl,rfl⟩ := (A a).forward hf
      exact ⟨⟨a,m⟩,Prod.ext hx (Subtype.ext (road_unique
        ((arc _).mp ((A a).route m).choose_spec) ((arc _).mp hf)))⟩
    rintro ⟨⟨a,m⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hh := ((A a).route m).choose_spec
    exact ⟨hh.1,(congrArg D.label hh.2).trans
      ((D.label_p _ _).trans (D.label_p _ _).symm)⟩

end Induced

end Atlas

end Exciton
