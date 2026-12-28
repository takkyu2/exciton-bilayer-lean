module

public import Exciton.VortEntry

/-! Reassemble the site labels as an entire integer array and an independent marking. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Glaze
variable {C : Type} [Fintype C] {D R Λ : ℝ} {A : ι → ℝ}

variable (d : Ink ι C D R) {B : ℕ} {α : ℝ} {φ : Wind N → ℝ} {p : Wind N}


abbrev Coloring (N : ι → ℕ) (C : Type) := Point N → C

def components (N : ι → ℕ) (C : Type) :
    (Faces N × Coloring N C) ≃ (Point N → Entry ι C) where
  toFun u x := (u.1 x,u.2 x)
  invFun v := (fun x => (v x).1,fun x => (v x).2)
  left_inv _ := rfl
  right_inv _ := rfl

def Ink.record (u : Faces N × Coloring N C) : Raw N := (u.1,fun x => d.write (u.2 x))

def Ink.factor (s : Coloring N C) := ∏ x, d.weight (s x)

theorem Ink.array (hd : Fintype.card ι ≤ 3) (u : Faces N × Coloring N C) :
    (d.palette N hd).array (components N C u) = d.record u := by
  change (∑ x, d.atSite x (u.1 x,u.2 x)) = _
  apply Prod.ext
  · funext y
    rw [Prod.fst_sum,Finset.sum_apply,sum_eq_single y]
    · simp [Ink.atSite,Ink.record]
    · intro x _ h; simp [Ink.atSite,Pi.single_eq_of_ne h.symm]
    simp
  funext y
  rw [Prod.snd_sum,Finset.sum_apply,sum_eq_single y]
  · simp [Ink.atSite,Ink.record]
  · intro x _ h; simp [Ink.atSite,Pi.single_eq_of_ne h.symm]
  simp

def Ink.term (A : ι → ℝ) (Λ : ℝ) (φ : Wind N → ℝ) (p : Wind N) (u : Faces N × Coloring N C) :=
  d.factor u.2 * orbitTest A Λ (shell φ) p (d.record u)

theorem Ink.expansion (hd : Fintype.card ι ≤ 3) (A : ι → ℝ) (Λ : ℝ) (φ : Wind N → ℝ)
    (p : Wind N) :
    drawIntegrand (d.palette N hd) A Λ φ p ∘ components N C = d.term A Λ φ p := by
  funext u
  rw [Function.comp_apply,drawIntegrand,Palette.value,d.array]
  rfl

def Ink.massAt (A : ι → ℝ) (Λ : ℝ) (φ : Wind N → ℝ) (p : Wind N) :=
  ∑' u, d.term A Λ φ p u

theorem Ink.fall (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (hφ : MildField φ α) (he : α ≤ 1/64)
    (hev : ∀ p, φ (-p) = φ p) (hp : p ∈ zone A univ) (hn : ‖whole A N p‖ ≤ 1/4)
    (hz : Summable (d.term A Λ φ 0)) (hu : Summable (d.term A Λ φ p))
    (hv : Summable (d.term A Λ φ (-p))) :
    d.massAt A Λ φ p + d.massAt A Λ φ (-p) ≤
      (2-‖whole A N p‖^2/8) * d.massAt A Λ φ 0 := by
  let g := drawIntegrand (d.palette N ha.dim) A Λ φ
  let e := components N C
  have hs (q : Wind N) (h : Summable (d.term A Λ φ q)) : Summable (g q) := by
    apply e.summable_iff.mp
    rwa [show g q ∘ e = _ from d.expansion ha.dim A Λ φ q]
  have ht (q : Wind N) : d.massAt A Λ φ q = ∑' a, g q a := by
    rw [Ink.massAt,← d.expansion ha.dim A Λ φ q]
    exact e.tsum_eq (g q)
  rw [ht p,ht (-p),ht 0]
  exact (d.palette N ha.dim).fall hd ha hc hb hw hφ he hev hp hn (hs _ hz) (hs _ hu) (hs _ hv)

end Exciton.Boreas.Vortex
