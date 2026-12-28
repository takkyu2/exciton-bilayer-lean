module

public import Exciton.GridStep
public import Exciton.GridParity

/-! The oriented dimers partition precisely the sites set aside for matching. -/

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

def plain (c : Full d s r) := vacant d s r c.2.val
def raw (c : Full d s r) := (c.1,c.2.val)
omit [NeZero s] [NeZero r] in
theorem raw_inj : Function.Injective (raw (d:=d) (s:=s) (r:=r)) := by
  intro c c' he
  exact Prod.ext (Prod.mk.inj he).1 (Subtype.ext (Prod.mk.inj he).2)

def partnered (c c' : Full d s r) := plain c ∧ mate s r c.1 c.2.val = raw c'

omit [NeZero r] in
theorem partners (h : Wide s r) (he : partnered c c') :
    partnered c' c ∧ blockDist c c' = 1 := by
  have hh := matching h c.1 he.1
  dsimp only at hh
  rw [he.2] at hh
  exact ⟨⟨hh.1,hh.2.1⟩,hh.2.2⟩

omit [NeZero r] in
theorem partner_exists (h : Wide s r) (he : plain c) : ∃ c', partnered c c' := by
  have hh := matching h c.1 he
  let z := mate s r c.1 c.2.val
  exact ⟨(z.1,⟨z.2,hh.1.1⟩),he,rfl⟩

omit [NeZero s] [NeZero r] in
theorem partner_unique {v : Full d s r} (he : partnered c c') (hf : partnered c v) :
    c' = v := raw_inj (he.2.symm.trans hf.2)

abbrev Duo (d : Bool) (s r : ℕ) :=
  {e : Full d s r × Full d s r // partnered e.1 e.2 ∧ ∃ i, road e.1 e.2 i}

abbrev Lone (d : Bool) (s r : ℕ) := {c : Full d s r // solo d s r c.2.val}

instance duoFinite (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] : Fintype (Duo d s r) := by
  classical exact Subtype.fintype _
instance loneFinite (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] : Fintype (Lone d s r) := by
  classical exact Subtype.fintype _

def inPair (c : Full d s r) (e : Duo d s r) := c = e.val.1 ∨ c = e.val.2

omit [NeZero r] in
theorem duo_exists (h : Wide s r) (he : plain c) : ∃ e, inPair c e := by
  obtain ⟨v,hv⟩ := partner_exists h he
  obtain ⟨hu,hd⟩ := partners h hv
  obtain ⟨i,hi|hi⟩ := unit_road hd
  · exact ⟨⟨(c,v),hv,i.val,hi⟩,.inl rfl⟩
  exact ⟨⟨(v,c),hu,i.val,hi⟩,.inr rfl⟩

variable {e f : Duo d s r}
omit [NeZero r] in
theorem plain_pair (h : Wide s r) (he : inPair c e) : plain c := by
  rcases he with rfl|rfl
  · exact e.property.1.1
  exact (partners h e.property.1).1.1

omit [NeZero r] in
theorem duo_unique (h : Wide s r) (he : inPair c e) (hf : inPair c f) : e = f := by
  obtain ⟨⟨p,q⟩,hp,i,hi⟩ := e
  obtain ⟨⟨v,w⟩,hv,j,hj⟩ := f
  simp only [inPair] at he hf
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl
  · obtain rfl := partner_unique hp hv
    rfl
  · obtain rfl := partner_unique hp (partners h hv).1
    exact (road_order hi hj).elim
  · obtain rfl := partner_unique (partners h hp).1 hv
    exact (road_order hi hj).elim
  obtain rfl := partner_unique (partners h hp).1 (partners h hv).1
  rfl

end Atlas

end Exciton
