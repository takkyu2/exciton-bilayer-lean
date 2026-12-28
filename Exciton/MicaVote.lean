module

public import Exciton.MicaReport
public import Exciton.MicaObserve
public import Exciton.HailSingle

/-! The observation and its gradient in a finite Boltzmann mixture. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {I : Type} [Fintype I] [Nonempty I] {U : I → E → ℝ} {G : I → E → E}
    {J : I → E → E →ₗ[ℝ] E} {ρ : I → ℝ} {q : I → E} {R : I → E → ℝ} {P : I → E → E}

omit [Nonempty I] in
theorem Quiet.fold {V : Type} [NormedAddCommGroup V] {F : I → E → V}
    (h : ∀ i, Quiet (F i)) : Quiet (fun x => ∑ i, F i x) := by
  choose K hk hh using fun i => (h i).limit
  exact ⟨fun x y => continuous_finsetSum _ (fun i _ => (h i).cont x y),∑ i, K i,
    sum_nonneg (fun _ _ => hk _),fun x => (norm_sum_le ..).trans (sum_le_sum fun _ _ => hh _ x)⟩

theorem freq_quiet (h : ∀ i, Jet (U i) (G i) (J i) D) (i : I) :
    Quiet (fun x => freq U x i) := by
  refine ⟨fun x y => freq_cont h x y i,1,zero_le_one,fun x => ?_⟩
  rw [Real.norm_eq_abs,abs_of_pos (freq_pos ..)]
  exact (single_le_sum (f:=freq U x) (fun j _ => (freq_pos ..).le) (mem_univ i)).trans_eq
    (freq_sum U x)

theorem sway_quiet (h : ∀ i, Jet (U i) (G i) (J i) D) (hg : ∀ i, Quiet (G i)) :
    Quiet (sway U G) :=
  Quiet.fold (F:=fun i x => freq U x i • G i x) (fun i => (freq_quiet h i).times (hg i))

def ballot (U R : I → E → ℝ) (x : E) := ∑ i, freq U x i * R i x

def levy (ρ r : I → ℝ) (q : I → E) :=
  (∑ i, ρ i • (r i • q i)) - (∑ i, ρ i*r i) • bias ρ q

def voter (U : I → E → ℝ) (G : I → E → E) (R : I → E → ℝ) (P : I → E → E) (x : E) :=
  sway U P x - levy (freq U x) (fun i => R i x) (fun i => G i x)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem ballot_band (U : I → E → ℝ) (h : ∀ i x, |R i x| ≤ K) (x : E) :
    |ballot U R x| ≤ K := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (g:=fun i => freq U x i*K) fun i _ => ?_).trans ?_)
  · rw [abs_mul,abs_of_pos (freq_pos ..)]
    exact mul_le_mul_of_nonneg_left (h _ _) (freq_pos ..).le
  rw [← sum_mul,freq_sum,one_mul]

theorem ballot_traced (h : ∀ i, Jet (U i) (G i) (J i) D) (hg : ∀ i, Quiet (G i))
    (hr : ∀ i, Traced (R i) (P i)) : Traced (ballot U R) (voter U G R P) := by
  have h₁ : Quiet (ballot U R) :=
    Quiet.fold (F:=fun i x => freq U x i * R i x) (fun i => (freq_quiet h i).prod (hr i).val)
  have h₂ : Quiet (sway U P) :=
    Quiet.fold (F:=fun i x => freq U x i • P i x) (fun i => (freq_quiet h i).times (hr i).grad)
  have h₃ := Quiet.fold (F:=fun i x => freq U x i • (R i x • G i x)) (fun i =>
    (freq_quiet h i).times ((hr i).val.times (hg i)))
  refine ⟨h₁,h₂.minus (h₃.minus (h₁.times (sway_quiet h hg))),fun x y s => ?_⟩
  have hs := HasDerivAt.fun_sum (u:=univ)
    (fun i _ => (freq_deriv h x y s i).fun_mul ((hr i).slope x y s))
  convert hs using 1 <;> try rfl
  rw [voter,map_sub,levy,map_sub,map_smul,smul_eq_mul,sub_sub_eq_add_sub]
  simp only [sway,dot_bias,map_sum,map_smul,smul_eq_mul]
  rw [sum_mul,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

end Exciton.Glaze
