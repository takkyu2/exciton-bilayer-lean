module

public import Exciton.FlakeGraph
public import Exciton.FlakeShift

/-! A Gaussian sweep followed by an exact sum of translated Boltzmann factors. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {I : Type} [Fintype I] {U : I → E → ℝ} {G : I → E → E}
    {J : I → E → E →ₗ[ℝ] E} {ρ : I → ℝ} {q : I → E}


variable [Nonempty I] {l : List E}

def shiftedU (L : E →ₗ[ℝ] E) (f : E → ℝ) (q : I → E) (ρ : I → ℝ) (i : I) :=
  shiftU L f (q i) (ρ i)

def slopes (L : E →ₗ[ℝ] E) (g : E → E) (q : I → E) (i : I) := shiftG L g (q i)

def jets (L : E →ₗ[ℝ] E) (H : E → E →ₗ[ℝ] E) (q : I → E) (i : I) := shiftH L H (q i)

def charges (f : E → ℝ) (q : I → E) (ρ : I → ℝ) (x : E) :=
  ∑ i, Real.exp (-ρ i) * shell f (x+q i)

theorem shiftedU_shell (hx : L x = x) (f : E → ℝ) (q : I → E) (ρ : I → ℝ) :
    shell (fee (shiftedU L f q ρ)) x = charges f q ρ x := by
  rw [shell,sub_eq_add_neg,Real.exp_add,fee_exact,pay,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Real.exp_add,← sub_eq_add_neg]
  exact shift_shell hx _ _ _

theorem Frame.stage [FiniteDimensional ℝ E] (hl : Frame l) (j : Jet f g H D) (hd : D ≤ 1/16)
    (L : E →ₗ[ℝ] E) (q : I → E) (ρ : I → ℝ) :
    Admits l (charges f q ρ) ∧
    ∀ x, L (cap l x) = cap l x →
      pool l (charges f q ρ) x =
        shell (fee (shiftedU L (sweep l f) (cap l ∘ q) ρ)) (cap l x) := by
  obtain ⟨h₁,h₂,_⟩ := hl.resolve j hd
  have hm := adm_sum (l:=l) (S:=univ) (u:=fun i y => Real.exp (-ρ i) * shell f (y+q i))
    (fun i _ => (h₁.translate _).scale _)
  refine ⟨hm.1,fun x hx => ?_⟩
  rw [shiftedU_shell hx]
  refine (hm.2 x).trans ?_
  simp only [charges,pool_mul,pool_shift,h₂,map_add,Function.comp_apply]

omit [Nonempty I] [Fintype I] in
theorem jets_graph (hc : ∀ y, ‖W (L y)‖ ≤ ‖W y‖)
    (hg : ∀ x, Graph W (L.comp (B.comp L)) (H x) (L z) d c)
    (q : I → E) (i : I) (x : E) :
    Graph W B (jets L H q i x) z d c :=
  (hg (L x + q i)).scale hc hc

def ChargeBound (W L : E →ₗ[ℝ] E) (f : E → ℝ) (g : E → E)
    (q : I → E) (ρ : I → ℝ) (z : E) (u c : ℝ) :=
  ∀ x, Expense W (penalty (freq (shiftedU L f q ρ) x) (fun i => slopes L g q i x)) z u c

theorem ChargeBound.graph (h : ChargeBound W L f g q ρ z u c)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hb : Fits W B (d+4*u))
    (hc : ∀ y, ‖W (L y)‖ ≤ ‖W y‖)
    (hg : ∀ x, Graph W (L.comp (B.comp L)) (H x) (L z) d c) (x : E) :
    Graph W B (rangeH (shiftedU L f q ρ) (slopes L g q) (jets L H q) x) z (d+4*u) c :=
  penalty_graph hd hu hb (jets_graph hc hg q) h x

theorem ChargeBound.jet [FiniteDimensional ℝ E]
    (h : ChargeBound LinearMap.id L f g q ρ 0 u 0)
    (hl : Mirror L) (j : Jet f g H D) (hu : 0 ≤ u) :
    Jet (fee (shiftedU L f q ρ)) (sway (shiftedU L f q ρ) (slopes L g q))
      (rangeH (shiftedU L f q ρ) (slopes L g q) (jets L H q)) (D+u) :=
  fee_jet (fun i => hl.shift j (q i) (ρ i)) hu (fun x y => (h x).base hu y)


end Exciton.Glaze
