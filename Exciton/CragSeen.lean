module

public import Exciton.CragRanks

/-! Earlier centers and balls keep the local constraints for every later input. -/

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

variable {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}

variable {d₀ : I → ℕ} {k₀ : ℕ} {f₀ : I → T₀ → ℝ}


theorem Seen.up (h : Seen c d₀ k₀ S Z₁) :
    Seen c d₀ (k₀+1) (S ∪ Blocks (sites c d₀ k₀) (rad (clock k₀)))
      (more Z₁ (sites c d₀ k₀) (clock k₀)) := by
  constructor
  · intro x m hx
    rcases hx with hx|⟨i,hi⟩
    · obtain ⟨i,h₁,h₂,h₃⟩ := h.centers x m hx
      exact ⟨i,Nat.lt_succ_of_lt h₁,h₂,h₃⟩
    exact ⟨i.val,Nat.lt_succ_of_le (batch_iff.mp i.property).le,(congrArg Prod.fst hi).symm,
      (congrArg Prod.snd hi).symm.trans (congrArg clock (batch_iff.mp i.property).symm)⟩
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨i,h₁,h₂⟩ := h.cover x hx
    exact ⟨i,Nat.lt_succ_of_lt h₁,h₂⟩
  obtain ⟨i,hi⟩ := blocks_mem.mp hx
  exact ⟨i.val,Nat.lt_succ_of_le (batch_iff.mp i.property).le,by rw [batch_iff.mp i.property]; exact hi⟩

theorem Seen.order (h : Seen c d₀ k₀ S Z₁) (g : Waves A a c d₀ V) :
    Boreas.order Z₁ (sites c d₀ k₀) (clock k₀) := by
  intro z m hz
  obtain ⟨i,hi,rfl,rfl⟩ := h.centers _ _ hz
  refine ⟨clock_strict hi,fun j => ?_⟩
  have hj := batch_iff.mp j.property
  have he := hi.trans_eq hj.symm
  exact g.apart _ _ (ne_of_apply_ne _ he.ne) he.le

theorem Seen.wave (h : Seen c d₀ k₀ S Z₁) (g : Waves A a c d₀ V)
    (j : batch d₀ k₀) (t : T₀) : V j.val t ∈ zone A S := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := h.cover x hx
  exact g.closed i _ (hi.trans_eq (batch_iff.mp j.property).symm) t _ (mem_ball.mpr hx)

theorem Seen.total (h : Seen c d₀ k₀ S Z₁) (g : Waves A a c d₀ V)
    (σ : batch d₀ k₀ → T₀) : Bath.total (restrictTo (batch d₀ k₀) V) σ ∈ zone A S :=
  (zone A S).sum_mem fun j _ => h.wave g j _

end Exciton.Boreas
