module

public import Exciton.TrayBins

/-! Every physical singleton contact occurs once in the reservoir Hamiltonian. -/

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

variable {m n : Twig d s r} {j₁' : Plot d s r}

open Reservoir
variable {l' : Lone d s r} {ω : ℝ}

abbrev LocalEdge (d : Bool) (s r : ℕ) :=
  {e : Lone d s r × Axis d // ∃ l : Lone d s r, tip (pack e.1.val,e.2) = pack l.val}

def edgeAll (z : Σ i : Rack d s r, Short i) : LocalEdge d s r :=
  ⟨((beginAt z.1 z.2).val,z.2.val.2),(endAt z.1 z.2).val,z.2.property.choose_spec⟩

omit [NeZero r] in
theorem local_exact (h : Wide s r) :
    Function.Bijective (edgeAll (d:=d) (s:=s) (r:=r)) := by
  constructor
  · rintro ⟨i,m⟩ ⟨j,n⟩ he
    have hm : (beginAt i m).val = (beginAt j n).val := congrArg (fun z : LocalEdge d s r => z.val.1) he
    have hh : i=j := (beginAt i m).property.symm.trans
      ((congrArg rackOf hm).trans (beginAt j n).property)
    subst j
    have hd : m.val.2 = n.val.2 := congrArg (fun z : LocalEdge d s r => z.val.2) he
    exact congrArg (fun e => (⟨i,e⟩ : Σ i : Rack d s r, Short i)) (Subtype.ext (Prod.ext (Subtype.ext hm) hd))
  rintro ⟨⟨x,i⟩,y,he⟩
  have hh : rackOf y = rackOf x := Subtype.ext (tray_tip h i he).symm
  exact ⟨⟨rackOf x,⟨(⟨x,rfl⟩,i),⟨y,hh⟩,he⟩⟩,rfl⟩

omit [NeZero s] [NeZero r] in
theorem local_distinct (h : Wide s r) (i : Rack d s r) (e : Short i) :
    beginAt i e ≠ endAt i e := by
  intro he
  have hh : tip (locate (beginAt i e),e.val.2) = locate (endAt i e) := e.property.choose_spec
  rw [← he] at hh
  exact Torus.proper (fun j => le_trans (by decide) (side_len h j)) (fun _ => 1)
    (locate (beginAt i e),e.val.2) hh

end Atlas

end Exciton
