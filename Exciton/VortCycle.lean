module

public import Exciton.VortSeam

/-! Bianchi identity, restriction to separated components, and control of the active support. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {M : Type} [AddCommGroup M] {f g : Point N → M}
    {a : ι} {c : ZMod (N i)} {q : Faces N} {u : Lines N}


def plaq (q : Faces N) (i j : ι) (x : Point N) := q x i j

structure Cycle (q : Faces N) : Prop where
  skew : ∀ i j, plaq q i j = -plaq q j i
  closed : ∀ i j k, diff j (plaq q i k) - diff k (plaq q i j) = diff i (plaq q j k)

section
omit [Fintype ι] [∀ i, NeZero (N i)]

theorem plaq_curl (u : Lines N) (i j : ι) : plaq (curl u) i j = diff i (u j) - diff j (u i) := rfl

theorem Cycle.diag (h : Cycle q) (i : ι) : plaq q i i = 0 := by
  funext x
  have he := congrFun (h.skew i i) x
  simp only [Pi.neg_apply] at he
  exact show plaq q i i x = 0 by omega

theorem curl_cycle (u : Lines N) : Cycle (curl u) := by
  constructor
  · intro i j; rw [plaq_curl,plaq_curl,neg_sub]
  intro i j k
  simp only [plaq_curl,diff_sub]
  rw [diff_comm j i,diff_comm k i,diff_comm j k]
  abel

theorem zero_cycle : Cycle (0 : Faces N) := by
  simpa [show curl (0 : Lines N) = 0 by ext; simp [curl]] using curl_cycle (0 : Lines N)

theorem Cycle.neg (h : Cycle q) : Cycle (-q) := by
  have e (i j : ι) : plaq (-q) i j = -plaq q i j := rfl
  have d (i : ι) (f : Point N → ℤ) : diff i (-f) = -diff i f := by
    ext; simp only [diff,Pi.neg_apply]; abel
  constructor
  · intro i j; rw [e,e,h.skew]
  intro i j k
  rw [e,e,e,d,d,d,← h.closed i j k]
  abel

end

theorem cycle_local (h : ∀ x : Point N, ∃ p : Faces N, Cycle p ∧
    ∀ y, distance x y ≤ 1 → q y = p y) : Cycle q := by
  constructor
  · intro i j; funext x
    obtain ⟨p,hp,he⟩ := h x
    simp only [Pi.neg_apply,plaq,he x (by simp)]
    exact congrFun (hp.skew i j) x
  intro i j k
  funext x
  obtain ⟨p,hp,he⟩ := h x
  have hx (a : ι) : q (x+Torus.unit N a) = p (x+Torus.unit N a) :=
    he _ (by simpa using along x x a)
  simp only [Pi.sub_apply,diff,plaq,he x (by simp),hx]
  exact congrFun (hp.closed i j k) x

theorem Cycle.left {p : Faces N} (h : Cycle (q+p)) (hq : onSites q X)
    (hp : onSites p Y) (ha : apart X Y 2) : Cycle q := by
  refine cycle_local fun x => ?_
  by_cases hx : ∃ y ∈ X, distance x y ≤ 1
  · obtain ⟨y,hy,hd⟩ := hx
    refine ⟨q+p,h,fun z hz => ?_⟩
    have hn : z ∉ Y := fun h' => by
      have hh := ha _ hy _ h'
      have ht := tri y x z
      rw [rev y x] at ht
      omega
    rw [Pi.add_apply,hp z hn,add_zero]
  exact ⟨0,zero_cycle,fun z hz => hq z fun h => hx ⟨z,h,hz⟩⟩

theorem History.card {B k : ℕ} (h : History B n X q m t l k) : X.card ≤ m := by
  induction h with
  | seed _ hm => simpa using hm
  | flip _ ih => exact ih
  | fuse _ _ _ _ ih ih' => exact (card_union_le _ _).trans (Nat.add_le_add ih ih')
  | wait _ _ _ _ ih => exact ih

end Exciton.Boreas.Vortex
