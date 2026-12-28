module

public import Exciton.MicaMerge
public import Exciton.CragFinish

/-! The dual route through each growing region also holds for the marked column. -/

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



omit [∀ i, NeZero (N i)] in
theorem Keep.inverse (h : Keep S Z₁ u) : Keep S Z₁ (fun x => (u x)⁻¹) :=
  ⟨fun x => inv_pos.mpr (h.pos x),h.flat.inv,fun x => (h.base x).inv h.pos,
    fun x m hx => (h.prior x m hx).inv h.pos⟩

variable (g : RoundData A a S Z₁ n c π₀) (hm : March A S c (rad n) l b)
include g hm

omit [DecidableEq I] in
theorem RoundData.mark_route (i : I) :
    Routes (Panel A S Z₁ l) b (1/16) (nearQ n (windows π₀ c) (coats π₀ c n) i) 0 := by
  have hh : Keep S Z₁ (focus (coats π₀ c n i) (windows π₀ c i) n) := by
    simpa only [escape,inv_inv] using (g.keep i).inverse
  refine test_route hm hh (cov_safe (m:=l) ?_)
  have hv := hm.progress g.sep (g.side i) g.stamp (i₀:=i) ⟨i,rfl⟩ (g.flat i)
  intro t v he p
  obtain ⟨T,hq,hs,hu⟩ := hv t v he
  exact hs.focused g.coef hq hu ((g.scene.band i).lower (g.scene.coat i)) p

variable [Fintype T₀] [Nonempty T₀]

theorem RoundData.mark_step (h₀ : 0 ≤ α) (h₁ : α ≤ 1)
    (hv : ∀ i a b, Light (c i) n α (V i a - V i b)) (f : I → T₀ → ℝ) :
    JointRun (Panel A S Z₁ l) (Panel A (S ∪ Blocks c (rad n)) (more Z₁ c n) (l++b))
      (cap l) (cap (l++b)) (zone A (S ∪ Blocks c (rad n))) (still A (S ∪ Blocks c (rad n)))
      b (Bath.total V) (Bath.total f) (64*(α*headroom)^2) := by
  have h := (g.pass hm h₀ h₁ hv).joint_run (g.mark_route hm) (fun _ hp => hm.1.frame.cross hp)
    (S:=zone A (S ∪ Blocks c (rad n))) (T':=still A (S ∪ Blocks c (rad n)))
    (fun p hp => by rw [hm.1.frame.cap_split]; exact projected_fix hm.1 hp)
    (fun _ hz => screen_fix hz) f
  have he : (cap b).comp (cap l) = cap (l++b) := LinearMap.ext hm.1.frame.cap_split
  rwa [he] at h

end Exciton.Boreas
