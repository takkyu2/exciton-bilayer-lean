module

public import Exciton.ContactTurn

/-! The Hermitian part at every time of the moving similarity has a common trace bound. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}

omit [DecidableEq T] [DecidableEq ι] in
theorem raised_eq (hn : 0 < n) (s : Finset T) (τ γ u t : ℝ) (f : ℝ → ℝ → ℝ) :
    (n:ℝ) • symmPart (pushed (D.thermal V τ t + (n:ℝ)⁻¹ • Thermal.source Z f)
        ((τ*(γ/2)) • D.faultsAt s) u) =
      symmPart (D.thermal (D.rotateSet s (u*(τ*(γ/2))) V) (n*τ) t) +
        Thermal.source Z f + (n*τ*(γ/2)) • D.faultsAt s := by
  generalize he : τ*(γ/2) = h
  change (n:ℝ) • symmPart (actBy (u • h • D.faultsAt s)
    (D.thermal V τ t + (n:ℝ)⁻¹ • Thermal.source Z f) + h • D.faultsAt s) = _
  rw [smul_smul,D.rotate_thermal,symm_add,symm_add,symm_real (n:ℝ)⁻¹,
    symm_self (show (Thermal.source Z f).IsHermitian from levels_adj _),symm_real,
    symm_self (Matrix.nonneg_iff_posSemidef.mp (D.faultsAt_ge s)).isHermitian,
    smul_add,smul_add,smul_smul,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_smul,
    ← symm_real,thermal,thermal,smul_smul,smul_smul,mul_neg,mul_assoc _ τ,he]

theorem raised_trace (hr : Routed D.label G g α) (hd : G.Degree d)
    (hb : 0 ≤ b') (hv : ∀ i, ‖V i‖ ≤ b')
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (hq : ∀ i a, a ∉ G.ends i → Commute (D.P a) (V i))
    (hg : D.uniform γ) (h : Small γ (Real.exp (2*(v*2))*b') C t d)
    (he : 0 ≤ τ) (ht : τ*(γ/2) ≤ v) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hx : ∀ i ∉ incident G s, V i = bundle α g 0 i)
    (hn : 0 < n) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (exp ((n:ℝ) • symmPart (pushed (D.thermal V τ t + (n:ℝ)⁻¹ • Thermal.source Z f)
        ((τ*(γ/2)) • D.faultsAt s) u))).trace.re ≤
    (Layout.factor K ν (n*τ) γ C t)^s.card *
      (exp (D.thermal (bundle α g 0) (n*τ) t + Thermal.source Z f)).trace.re := by
  have hu' : |u*(τ*(γ/2))| ≤ v := by
    have hh := mul_nonneg he (half_pos hg.1).le
    rw [abs_of_nonneg (mul_nonneg hu.1 hh)]
    exact (mul_le_of_le_one_left hh hu.2).trans ht
  have hy (i : ι) (hi : i ∉ incident G s) :
      D.rotateSet s (u*(τ*(γ/2))) V i = bundle α g 0 i := by
    rw [rotateSet,hx i hi]
    exact act_trivial ((D.faults_remote hr fun a ha ha' =>
      hi (in_incident.mpr ⟨a,ha,ha'⟩)).smul_left _)
  refine D.patch_thermal hr 0 hd (by positivity)
    (V:=D.rotateSet s (u*(τ*(γ/2))) V) (fun i => D.rotate_norm hu' (hv i) (hq i) s)
    (fun a i ha => act_zero ((D.faults_proj s a).smul_left _) (hz a i ha))
    hg h (by positivity) hK hν hf hy ?_ (D.raised_eq hn ..).le
  exact IsHermitian.smul (by simp [IsHermitian,symmPart,add_comm]) (by simp [IsSelfAdjoint])

end Layout

end Embed

end Exciton
