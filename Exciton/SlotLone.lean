module

public import Exciton.SlotSpectator

/-! Spectator deltas inside a register of singletons, including every site of the same register apart from the two endpoints. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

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

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

omit [NeZero s] [NeZero r] [∀ (i : Axis d), NeZero (N i)] in
theorem lone_test {i j : Rack d s r} {l : Bin i} {p : Bin j}
    (he : lonePlace o l.val = lonePlace o' p.val) : (o,i) = (o',j) := by
  have hl : l.val = p.val := Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst he))
  exact Prod.ext (congrArg Prod.snd he) (l.property.symm.trans ((congrArg rackOf hl).trans p.property))

theorem atom_fixed (σ τ : Board s r N) (o : Point N) (i : Rack d s r) (p q : Bin i) :
    Desk.ExceptTwo (lonePlace o p.val) (lonePlace o q.val) (basis h hu hw N σ) (basis h hu hw N τ) ↔
    Desk.Except (.inr (o,i)) σ τ ∧ Atom.agree p q (trayState σ o i) (trayState τ o i) := by
  have hr := read_back h hu hw
    (fun a => a ≠ lonePlace o p.val ∧ a ≠ lonePlace o q.val) σ τ
  simp only [and_imp] at hr
  rw [Desk.ExceptTwo,hr]
  constructor
  · rintro ⟨he,hf⟩
    constructor
    · rintro (z|⟨z,j⟩) hz
      · exact (both_arms (forestState σ z) (forestState τ z)).mp fun b =>
          he z b (by simp [lonePlace,treePlace]) (by simp [lonePlace,treePlace])
      exact Finset.ext fun l => hf z j l (fun e => hz (congrArg Sum.inr (lone_test e)))
        (fun e => hz (congrArg Sum.inr (lone_test e)))
    intro l hp hq
    exact hf o i l (fun e => hp (Subtype.ext (Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst e)))))
      (fun e => hq (Subtype.ext (Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst e)))))
  rintro ⟨he,hf⟩
  constructor
  · exact fun z b _ _ => congrArg (armCoord b) (he (.inl z) (by simp))
  intro z j l hp hq
  by_cases hz : (z,j) = (o,i)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    exact hf l (fun e => hp (by rw [e])) (fun e => hq (by rw [e]))
  exact iff_of_eq (congrArg (fun x : Finset (Bin j) => l ∈ x)
    (he (.inr (z,j)) (fun e => hz (Sum.inr.inj e))))

end Atlas

end Exciton
